// The JSON routes of the web-frameworks benchmark on Node's own server.
import { createServer } from 'node:http';

const jsonType = /^(?:application\/(?:json|jsonrequest)|text\/x-json|[^/\s]+\/[^/\s]+\+json)$/;

function reply(res, value) {
  if (value === undefined) return res.writeHead(400).end();
  const body = JSON.stringify(value);
  res.writeHead(200, { 'Content-Type': 'application/json', 'Content-Length': Buffer.byteLength(body) });
  res.end(body);
}

function user(path) {
  let id;
  try {
    id = decodeURIComponent(path);
  } catch {
    return undefined;
  }
  return id.length === 8 && /^[0-9]{8}$/.test(id) ? { id } : undefined;
}

function serialization(query) {
  const [[name, seed] = [], ...more] = new URLSearchParams(query);
  if (name !== 'seed' || more.length || seed.length !== 8 || !/^[a-z]{8}$/.test(seed)) return undefined;
  return Array.from({ length: 100 }, () => ({ seed }));
}

function deserialization(body) {
  let items;
  try {
    items = JSON.parse(body)?.items;
  } catch {
    return undefined;
  }
  if (!Array.isArray(items) || items.length !== 100) return undefined;
  let checksum = 0;
  for (const item of items) {
    const id = item?.id;
    if (!Number.isInteger(id) || id < 0 || id > 1000000) return undefined;
    checksum += id;
  }
  return { count: 100, checksum };
}

createServer((req, res) => {
  const cut = req.url.indexOf('?');
  const path = cut < 0 ? req.url : req.url.slice(0, cut);
  const query = cut < 0 ? '' : req.url.slice(cut + 1);
  const route = `${req.method} ${path}`;
  if (route === 'GET /' || route === 'POST /user') return res.end();
  if (route.startsWith('GET /user/')) return reply(res, user(path.slice(6)));
  if (route === 'GET /serialization') return reply(res, serialization(query));
  if (route !== 'POST /deserialization') return res.writeHead(404).end();
  const type = (req.headers['content-type'] ?? '').split(';', 1)[0].trim().toLowerCase();
  if (!jsonType.test(type)) return res.writeHead(415).end();
  if (query) return res.writeHead(400).end();
  const chunks = [];
  req.on('data', (chunk) => chunks.push(chunk));
  req.on('end', () => reply(res, deserialization(Buffer.concat(chunks).toString())));
}).listen(3000);
