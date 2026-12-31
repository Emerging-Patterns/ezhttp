# Changelog

## [0.62.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.61.0...v0.62.0) (2026-12-31)


### Performance Improvements

* a reply is not walked, nor its request shared, for the end of a connection that goes on ([#177](https://github.com/Emerging-Patterns/ezhttp/issues/177)) ([53382eb](https://github.com/Emerging-Patterns/ezhttp/commit/53382ebc1f8fa56edb4071308614d28188813e6a))

## [0.61.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.60.0...v0.61.0) (2026-12-31)


### Performance Improvements

* a plain head is read in one pass ([#175](https://github.com/Emerging-Patterns/ezhttp/issues/175)) ([752c336](https://github.com/Emerging-Patterns/ezhttp/commit/752c33650d94f9d10f67fbc936a64b8ff3a0ed8d))

## [0.60.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.59.0...v0.60.0) (2026-12-31)


### Performance Improvements

* requests sent one after another cost the same however many wait ([#173](https://github.com/Emerging-Patterns/ezhttp/issues/173)) ([3fa0de7](https://github.com/Emerging-Patterns/ezhttp/commit/3fa0de7051adc5b97edc577b022ff154dc9d06ed))

## [0.59.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.58.0...v0.59.0) (2026-12-31)


### Features

* http.idle.within names how long an idle connection is kept ([#171](https://github.com/Emerging-Patterns/ezhttp/issues/171)) ([603ebdb](https://github.com/Emerging-Patterns/ezhttp/commit/603ebdb41056cf5523c5dfa8ad80df7b6dced563))


### Bug Fixes

* a refused request with a long body no longer ends a JavaScript build ([#172](https://github.com/Emerging-Patterns/ezhttp/issues/172)) ([d35ef44](https://github.com/Emerging-Patterns/ezhttp/commit/d35ef44d90acee2ec07b6df9be1892de9bf959a2))


### Performance Improvements

* a chunked body is read off its octets, never as text ([#169](https://github.com/Emerging-Patterns/ezhttp/issues/169)) ([1e50dda](https://github.com/Emerging-Patterns/ezhttp/commit/1e50dda0405dfd127c89fad513ee04af67605925))

## [0.58.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.57.0...v0.58.0) (2026-12-31)


### Bug Fixes

* a HEAD the server refuses is answered without a body ([#164](https://github.com/Emerging-Patterns/ezhttp/issues/164)) ([a55cc9d](https://github.com/Emerging-Patterns/ezhttp/commit/a55cc9d232156e714b61d1c2d06e19dbb49e6d39))
* a reply that ends its connection is not cut by what the client still sends ([#167](https://github.com/Emerging-Patterns/ezhttp/issues/167)) ([b5604cb](https://github.com/Emerging-Patterns/ezhttp/commit/b5604cb3f934b09e83fcb470ddd10906af3de584))

## [0.57.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.56.0...v0.57.0) (2026-12-31)


### Bug Fixes

* a reply says its length once, and the server says it ([#163](https://github.com/Emerging-Patterns/ezhttp/issues/163)) ([39d4c67](https://github.com/Emerging-Patterns/ezhttp/commit/39d4c67e8c1b2f462483d5c0cbb6da0e3ea0680d))
* a reply to HEAD has the Content-Length the GET has ([#161](https://github.com/Emerging-Patterns/ezhttp/issues/161)) ([984de71](https://github.com/Emerging-Patterns/ezhttp/commit/984de714bddf2f15cb43d6fd6d08159509a05b2c))

## [0.56.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.55.0...v0.56.0) (2026-12-31)


### Features

* a server with no end stops cleanly on SIGTERM and SIGINT ([#155](https://github.com/Emerging-Patterns/ezhttp/issues/155)) ([325a50b](https://github.com/Emerging-Patterns/ezhttp/commit/325a50b14321b1132014aeb0a7279a20df005d71))


### Bug Fixes

* a body in very many pieces no longer ends a JavaScript server ([#157](https://github.com/Emerging-Patterns/ezhttp/issues/157)) ([f46c460](https://github.com/Emerging-Patterns/ezhttp/commit/f46c460bbfa82bfea9242d17b299171aae310f15))
* a long reply head no longer ends a JavaScript program that fetches ([#158](https://github.com/Emerging-Patterns/ezhttp/issues/158)) ([f1684a4](https://github.com/Emerging-Patterns/ezhttp/commit/f1684a4deceb1c8663548958ced824d4cddd6090))
* a signal just after a server starts no longer kills it ([#160](https://github.com/Emerging-Patterns/ezhttp/issues/160)) ([7e47f50](https://github.com/Emerging-Patterns/ezhttp/commit/7e47f508f20c38977c038534827e32e9268960c7))
* a stop no longer resets the clients that connect as it ends ([#159](https://github.com/Emerging-Patterns/ezhttp/issues/159)) ([e75e871](https://github.com/Emerging-Patterns/ezhttp/commit/e75e87136922bdf1733eb6797e84e59f44895b6b))

## [0.55.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.54.0...v0.55.0) (2026-12-31)


### Bug Fixes

* a long address or head no longer ends a JavaScript server ([#153](https://github.com/Emerging-Patterns/ezhttp/issues/153)) ([e8b31a4](https://github.com/Emerging-Patterns/ezhttp/commit/e8b31a4d1aae95e65eb33b2a50b7b19b8e725870))

## [0.54.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.53.0...v0.54.0) (2026-12-31)


### Performance Improvements

* a head that has not ended is held in its octets ([#151](https://github.com/Emerging-Patterns/ezhttp/issues/151)) ([2cea3ec](https://github.com/Emerging-Patterns/ezhttp/commit/2cea3eceda3eb4703738008afc7cbbce1ba3687c))

## [0.53.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.52.0...v0.53.0) (2026-12-31)


### Bug Fixes

* a log line that cannot be written is dropped, not the end of the server ([#149](https://github.com/Emerging-Patterns/ezhttp/issues/149)) ([2bb51a5](https://github.com/Emerging-Patterns/ezhttp/commit/2bb51a5a8bbbcebcd7d9a7433bbf8d7a02aa3919))

## [0.52.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.51.0...v0.52.0) (2026-12-31)


### Features

* a serve can adorn the replies the server writes itself ([#147](https://github.com/Emerging-Patterns/ezhttp/issues/147)) ([cb01abb](https://github.com/Emerging-Patterns/ezhttp/commit/cb01abbab2ce8fe270aade4e051143498474b8cd))

## [0.51.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.50.0...v0.51.0) (2026-12-31)


### Bug Fixes

* a request line is never read as a header, and a full URL in it is taken ([#145](https://github.com/Emerging-Patterns/ezhttp/issues/145)) ([b0c475b](https://github.com/Emerging-Patterns/ezhttp/commit/b0c475b353bcfa634aa643420b8b75933173ab9c))

## [0.50.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.49.0...v0.50.0) (2026-12-30)


### Performance Improvements

* a text reply's head is written without copying its fields again ([#143](https://github.com/Emerging-Patterns/ezhttp/issues/143)) ([6747579](https://github.com/Emerging-Patterns/ezhttp/commit/674757958993660bcd182fa1b4ff15bb3cb79d38))

## [0.49.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.48.0...v0.49.0) (2026-12-30)


### Performance Improvements

* a request's head is read with half the instructions ([#141](https://github.com/Emerging-Patterns/ezhttp/issues/141)) ([4290d39](https://github.com/Emerging-Patterns/ezhttp/commit/4290d390d138bed349beea1c9706264635ae108c))

## [0.48.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.47.0...v0.48.0) (2026-12-30)


### Performance Improvements

* **server:** a chunked body's line in pieces is searched once ([#140](https://github.com/Emerging-Patterns/ezhttp/issues/140)) ([1a7dde6](https://github.com/Emerging-Patterns/ezhttp/commit/1a7dde6a5b3566ee09a70ed3d599ddf195ae184f))
* **server:** a head that arrives in pieces is searched once ([#138](https://github.com/Emerging-Patterns/ezhttp/issues/138)) ([7d3332b](https://github.com/Emerging-Patterns/ezhttp/commit/7d3332bfe5e3a0b345af9f03f62ce227e2c1f80f))

## [0.47.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.46.0...v0.47.0) (2026-12-30)


### Features

* limits on the size of a request's head and body ([#136](https://github.com/Emerging-Patterns/ezhttp/issues/136)) ([ac3566d](https://github.com/Emerging-Patterns/ezhttp/commit/ac3566d9cda5be2ca9837ffb01ca3b049378fc2f))

## [0.46.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.45.0...v0.46.0) (2026-12-30)


### Bug Fixes

* **server:** a client that keeps sending no longer holds up the others ([#133](https://github.com/Emerging-Patterns/ezhttp/issues/133)) ([5466804](https://github.com/Emerging-Patterns/ezhttp/commit/5466804419d6e98a5aa9fc967c4402d401c991a2))
* **server:** a lost client of a streamed reply closes its channel ([#134](https://github.com/Emerging-Patterns/ezhttp/issues/134)) ([a5a36ec](https://github.com/Emerging-Patterns/ezhttp/commit/a5a36ec4317ead96fea4cb7afc8e09530564246d))

## [0.45.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.44.0...v0.45.0) (2026-12-30)


### Performance Improvements

* a reply's text is counted in the walk that finds it plain ([#131](https://github.com/Emerging-Patterns/ezhttp/issues/131)) ([8257221](https://github.com/Emerging-Patterns/ezhttp/commit/8257221267928196a037714c7d82295485001884))

## [0.44.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.43.0...v0.44.0) (2026-12-30)


### Performance Improvements

* a plain character of a reply is written without a list made of it ([#128](https://github.com/Emerging-Patterns/ezhttp/issues/128)) ([ffdeaea](https://github.com/Emerging-Patterns/ezhttp/commit/ffdeaea6b020df76e26cc41a67d1c7ba398641f2))
* a reply in ASCII is sent as it is ([#130](https://github.com/Emerging-Patterns/ezhttp/issues/130)) ([a17a0c2](https://github.com/Emerging-Patterns/ezhttp/commit/a17a0c2de13ad87e6cc9fef19704d5e1de29b059))

## [0.43.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.42.0...v0.43.0) (2026-12-30)


### Bug Fixes

* **server:** a blank line before a request is passed over ([#124](https://github.com/Emerging-Patterns/ezhttp/issues/124)) ([fbae3cb](https://github.com/Emerging-Patterns/ezhttp/commit/fbae3cb8bf6f15bcf323edf770d100ca4b7bf00a))

## [0.42.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.41.0...v0.42.0) (2026-12-30)


### ⚠ BREAKING CHANGES

* **server:** requests with such a header line, which were served, get a 400.

### Bug Fixes

* **server:** a header line without a proper name is refused ([#121](https://github.com/Emerging-Patterns/ezhttp/issues/121)) ([ad961c0](https://github.com/Emerging-Patterns/ezhttp/commit/ad961c0145e39a192733196291d588f04c67d76d))


### Performance Improvements

* **server:** a request's header names are checked once ([#123](https://github.com/Emerging-Patterns/ezhttp/issues/123)) ([e36e7cc](https://github.com/Emerging-Patterns/ezhttp/commit/e36e7ccd7ae19b240095bb76ce312d18691b2e18))

## [0.41.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.40.0...v0.41.0) (2026-12-30)


### ⚠ BREAKING CHANGES

* **server:** requests that were served are refused: a request line with more or fewer than three words or a version other than HTTP/1.x, and a transfer coding beside chunked.

### Bug Fixes

* **server:** a request line is three words, and chunked the only coding ([#119](https://github.com/Emerging-Patterns/ezhttp/issues/119)) ([ab73d85](https://github.com/Emerging-Patterns/ezhttp/commit/ab73d8501df7cc149cf9c100cb3858dc6e677093))

## [0.40.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.39.0...v0.40.0) (2026-12-30)


### Features

* **server:** a client that expects 100 Continue is sent it ([#117](https://github.com/Emerging-Patterns/ezhttp/issues/117)) ([796566d](https://github.com/Emerging-Patterns/ezhttp/commit/796566dc58bb46a7bf8d099d8547701017065a4c))

## [0.39.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.38.0...v0.39.0) (2026-12-30)


### Features

* **json:** JSON is read from a body's octets ([#116](https://github.com/Emerging-Patterns/ezhttp/issues/116)) ([41a5f38](https://github.com/Emerging-Patterns/ezhttp/commit/41a5f3831c13b4337d1e3900b5843d1f009e3109))
* **server:** a request's body stays in its octets ([#114](https://github.com/Emerging-Patterns/ezhttp/issues/114)) ([3e784b6](https://github.com/Emerging-Patterns/ezhttp/commit/3e784b6f72cab35eae5e119b4c4f535d78d97deb))

## [0.38.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.37.0...v0.38.0) (2026-12-30)


### Features

* **server:** a connection serves one request after another ([#112](https://github.com/Emerging-Patterns/ezhttp/issues/112)) ([8b6de1e](https://github.com/Emerging-Patterns/ezhttp/commit/8b6de1efc35bde42be4249e872fdcfa1a43ed2d7))

## [0.37.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.36.0...v0.37.0) (2026-12-30)


### Features

* **client:** Response and what is read off it can be imported by a proof ([#108](https://github.com/Emerging-Patterns/ezhttp/issues/108)) ([113bd3f](https://github.com/Emerging-Patterns/ezhttp/commit/113bd3ffac3f67d6f4360f7e5fcaeb94d7e19687))

## [0.36.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.35.0...v0.36.0) (2026-12-29)


### Features

* **qs:** target_path and target_query, the two parts of a request target ([#103](https://github.com/Emerging-Patterns/ezhttp/issues/103)) ([46598bf](https://github.com/Emerging-Patterns/ezhttp/commit/46598bf56a73b6bce814bf598271374971569fad))

## [0.35.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.34.0...v0.35.0) (2026-12-29)


### Features

* **server:** a quiet client no longer holds a connection, and six fixes ([#101](https://github.com/Emerging-Patterns/ezhttp/issues/101)) ([375da50](https://github.com/Emerging-Patterns/ezhttp/commit/375da50fb01e18ca1bea7ae3e610f82ccc07b94b))

## [0.34.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.33.0...v0.34.0) (2026-12-29)


### ⚠ BREAKING CHANGES

* `http.get_opts` and `http.request_opts` with `follow` set no longer send `Authorization`, `Cookie`, `Proxy-Authorization` or `Host` past a redirect to another scheme, host or port.

### Bug Fixes

* a chunked body cut before its last chunk is torn ([9031ab0](https://github.com/Emerging-Patterns/ezhttp/commit/9031ab0bba6cc857b0ce30306c3aa9f52ec7d92f))
* a Content-Length is read or refused, never ignored ([9031ab0](https://github.com/Emerging-Patterns/ezhttp/commit/9031ab0bba6cc857b0ce30306c3aa9f52ec7d92f))
* a long chunk size no longer ends the program ([9031ab0](https://github.com/Emerging-Patterns/ezhttp/commit/9031ab0bba6cc857b0ce30306c3aa9f52ec7d92f))
* a redirect to another origin leaves the caller's credentials behind ([#99](https://github.com/Emerging-Patterns/ezhttp/issues/99)) ([9031ab0](https://github.com/Emerging-Patterns/ezhttp/commit/9031ab0bba6cc857b0ce30306c3aa9f52ec7d92f))
* the server waits for a chunked request body ([9031ab0](https://github.com/Emerging-Patterns/ezhttp/commit/9031ab0bba6cc857b0ce30306c3aa9f52ec7d92f))

## [0.33.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.32.0...v0.33.0) (2026-12-28)


### Bug Fixes

* a program can hold two versions of ezhttp ([#97](https://github.com/Emerging-Patterns/ezhttp/issues/97)) ([7d5f084](https://github.com/Emerging-Patterns/ezhttp/commit/7d5f0843e045b419147d4e45347fb6dd62932591))

## [0.32.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.31.0...v0.32.0) (2026-12-28)


### Features

* a URL's host may be an IPv6 address ([#93](https://github.com/Emerging-Patterns/ezhttp/issues/93)) ([cd74bb7](https://github.com/Emerging-Patterns/ezhttp/commit/cd74bb7bb5f502c12f30e4decd011d7c4660e9f1))

## [0.31.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.30.0...v0.31.0) (2026-12-28)


### ⚠ BREAKING CHANGES

* parse_url gives Bad for a port that is not a number up to 65535 where it gave the scheme's default port, and a request to a scheme other than http and https is not sent.

### Bug Fixes

* a URL with a bad port or another scheme is refused, not guessed at ([#91](https://github.com/Emerging-Patterns/ezhttp/issues/91)) ([f7ad7bc](https://github.com/Emerging-Patterns/ezhttp/commit/f7ad7bc1e1ab933ff557c996849fd239bf6d799d))

## [0.30.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.29.0...v0.30.0) (2026-12-28)


### ⚠ BREAKING CHANGES

* a header value or URL cannot add a line to a request or a reply ([#89](https://github.com/Emerging-Patterns/ezhttp/issues/89))

### Bug Fixes

* a header value or URL cannot add a line to a request or a reply ([#89](https://github.com/Emerging-Patterns/ezhttp/issues/89)) ([750456f](https://github.com/Emerging-Patterns/ezhttp/commit/750456f366c9ffd2b019a93ee7923bbb7b03e5e6))

## [0.29.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.28.0...v0.29.0) (2026-12-26)


### Features

* **client:** keep connections open between GETs ([#84](https://github.com/Emerging-Patterns/ezhttp/issues/84)) ([4afb081](https://github.com/Emerging-Patterns/ezhttp/commit/4afb081116e78660031412cf42fe238c69e1898c))

## [0.28.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.27.0...v0.28.0) (2026-12-26)


### Bug Fixes

* **client:** bound HTTPS sends by the exchange's timeout ([#81](https://github.com/Emerging-Patterns/ezhttp/issues/81)) ([68e9baa](https://github.com/Emerging-Patterns/ezhttp/commit/68e9baabd7ed903c29544c9554cd069a49ba7a15))


### Performance Improvements

* send small messages at once ([#82](https://github.com/Emerging-Patterns/ezhttp/issues/82)) ([2610484](https://github.com/Emerging-Patterns/ezhttp/commit/2610484baf698883f9b1c1cb010106ea98ec513e))

## [0.27.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.26.0...v0.27.0) (2026-12-25)


### Bug Fixes

* **lint:** bolt 1.88.0, shorter ez.toml ([#79](https://github.com/Emerging-Patterns/ezhttp/issues/79)) ([56ea9f3](https://github.com/Emerging-Patterns/ezhttp/commit/56ea9f33390f89439c208b7fc6e8f0b3b3370814))

## [0.26.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.25.0...v0.26.0) (2026-11-16)


### Bug Fixes

* **deps:** ezjson 1.5.0 ([#74](https://github.com/Emerging-Patterns/ezhttp/issues/74)) ([63c438e](https://github.com/Emerging-Patterns/ezhttp/commit/63c438e2494aa18726d87689cc0451abe81bc4c6))

## [0.25.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.24.0...v0.25.0) (2026-11-16)


### Bug Fixes

* **lint:** ez 1.16.0, bolt 1.66.0; clear bolt findings ([#71](https://github.com/Emerging-Patterns/ezhttp/issues/71)) ([51cc94e](https://github.com/Emerging-Patterns/ezhttp/commit/51cc94e533ec8b8d05569c9e0a1728d7c02f9749))

## [0.24.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.23.0...v0.24.0) (2026-11-09)


### Bug Fixes

* **deps:** import ezjson by its hub name, ezjson@1.2.0.0 ([#69](https://github.com/Emerging-Patterns/ezhttp/issues/69)) ([0051712](https://github.com/Emerging-Patterns/ezhttp/commit/0051712f3a7dfc0060d4ec19803800400fb4d185))

## [0.23.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.22.0...v0.23.0) (2026-11-07)


### Bug Fixes

* a lost connection's step is Dropped, so ezhttp checks on bend 2.0.40 ([#66](https://github.com/Emerging-Patterns/ezhttp/issues/66)) ([59fbccc](https://github.com/Emerging-Patterns/ezhttp/commit/59fbcccec4924d51b91b932a34cd0ad3f229eb73))

## [0.22.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.21.0...v0.22.0) (2026-10-25)


### Features

* **nix:** build and check on x86_64-linux, aarch64-linux and aarch64-darwin ([#61](https://github.com/Emerging-Patterns/ezhttp/issues/61)) ([beba19e](https://github.com/Emerging-Patterns/ezhttp/commit/beba19e3e4caeca817aeae4fd8723149245dcd0b))

## [0.21.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.20.0...v0.21.0) (2026-10-23)


### ⚠ BREAKING CHANGES

* **client:** Client.Response is Response{status, headers, reason, bytes}; the eager `body` text is gone, and body_text(bytes) decodes it as UTF-8 when asked. Wire.wire.talk, talk.timed and run answer IO(Wire.Answer) (Failed{answer} or Received{octets}); http.heard is replaced by http.answer. wirespec's Got and the old read state are gone: wire.got(method) is an Http.Hear, Read is Again{hear} | Heard{}, and wire.read.next takes the state and a receive's text. Http.parse.frame, parse.agree, parse.te and parse.te.clash are replaced by head.plan and plan.text.

### Features

* **client:** read responses on packed octets, decode the body on demand ([#58](https://github.com/Emerging-Patterns/ezhttp/issues/58)) ([cab153b](https://github.com/Emerging-Patterns/ezhttp/commit/cab153b2bf4308127f454d8e204e6c85ae50aaaa))

## [0.20.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.19.0...v0.20.0) (2026-10-23)


### ⚠ BREAKING CHANGES

* **server:** connections are served concurrently, not one at a time; limited serves return once every forked connection is closed; replies are sent with bend-kit-wire's send.words; server.reply (the CORS helper) is renamed server.reply.text.

### Features

* **server:** fork per connection, a context for the handler, byte replies ([#56](https://github.com/Emerging-Patterns/ezhttp/issues/56)) ([9eaa048](https://github.com/Emerging-Patterns/ezhttp/commit/9eaa048b3e33667a65a3ca0bd5e673442612a6dc))

## [0.19.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.18.0...v0.19.0) (2026-10-23)


### ⚠ BREAKING CHANGES

* Client.Response is a Type with a new `bytes` field; Body is a Type and Body.Octets holds Bytes (`octets_list_body` takes the old list); form_file takes Bytes and form_field/form_file return Form.Upload; Form.Form is a Type; parse_response reads octets, one character each; post_req/put_req/delete_req take a text body.

### Features

* byte-exact bodies: what arrives is octets, octet bodies are Bytes ([#54](https://github.com/Emerging-Patterns/ezhttp/issues/54)) ([aca9eba](https://github.com/Emerging-Patterns/ezhttp/commit/aca9eba2b4c2143ddf54b50fba1595c8a4b1df2c))

## [0.18.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.17.0...v0.18.0) (2026-10-23)


### ⚠ BREAKING CHANGES

* **client:** EZ_LIBSSL is no longer read; set BEND_LIBSSL. A failed resolve names an errno (ENOENT, EAGAIN, ...) instead of an EAI_ code; a failed TLS handshake is `<name> (<n>): <reason>` instead of an SSL_ERROR code; a send over TLS is not bounded by the timeout; a body octet past 255 is sent as its low 8 bits instead of being refused.

### Features

* **client:** run the client over bend-kit-wire's sockets ([#52](https://github.com/Emerging-Patterns/ezhttp/issues/52)) ([6e3170c](https://github.com/Emerging-Patterns/ezhttp/commit/6e3170c89e29d59cfb567bf7e891a3052cfe0a93))

## [0.17.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.16.0...v0.17.0) (2026-10-23)


### Features

* **text:** unquote, query strings, html_unescape and the Cookie header sent back ([#44](https://github.com/Emerging-Patterns/ezhttp/issues/44)) ([d1b1669](https://github.com/Emerging-Patterns/ezhttp/commit/d1b1669dfae15f2e808eae677cbe58ca630eaa71))

## [0.16.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.15.0...v0.16.0) (2026-10-23)


### ⚠ BREAKING CHANGES

* **client:** Client.Response{status, headers, body} is now Client.Response{status, headers, body, reason}; a pattern match on it needs the fourth field (`_reason`).

### Features

* **client:** name the cause of a failed connection; expose the reason phrase ([#43](https://github.com/Emerging-Patterns/ezhttp/issues/43)) ([208f3d5](https://github.com/Emerging-Patterns/ezhttp/commit/208f3d5a441492947e5a3023a0a18c886a83205f))

## [0.15.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.14.0...v0.15.0) (2026-10-23)


### Performance Improvements

* **client:** judge chunked responses read by read, in linear time ([#45](https://github.com/Emerging-Patterns/ezhttp/issues/45)) ([c392d73](https://github.com/Emerging-Patterns/ezhttp/commit/c392d73641415e1dc4e5b4bf8ac0c5ee56d0e2b3))

## [0.14.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.13.0...v0.14.0) (2026-10-23)


### Features

* **client:** multipart/form-data bodies sent byte for byte; read responses by request method ([#40](https://github.com/Emerging-Patterns/ezhttp/issues/40)) ([6252588](https://github.com/Emerging-Patterns/ezhttp/commit/62525882935dbbd6e52c75a3405921ff1a3799e6))

## [0.13.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.12.0...v0.13.0) (2026-10-23)


### Features

* **client:** timed requests for every method; fix method on the wire and default-header overrides ([#38](https://github.com/Emerging-Patterns/ezhttp/issues/38)) ([91af3fb](https://github.com/Emerging-Patterns/ezhttp/commit/91af3fb92cbae3fd08a7387e97b1a76f9657e61c))

## [0.12.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.11.0...v0.12.0) (2026-10-23)


### Bug Fixes

* Host with port, complete-response reads, relative redirects, reason-phrases ([#36](https://github.com/Emerging-Patterns/ezhttp/issues/36)) ([4f90e37](https://github.com/Emerging-Patterns/ezhttp/commit/4f90e377f1bf0a0a4f55d9e49fb6df8198e1a650))

## [0.11.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.10.0...v0.11.0) (2026-10-23)


### Features

* **client:** GET timeout and redirect following, and html_escape (HTTP-CLI, HTTP-REDIR, HTTP-HTML) ([#33](https://github.com/Emerging-Patterns/ezhttp/issues/33)) ([e1d0223](https://github.com/Emerging-Patterns/ezhttp/commit/e1d02233752832ec3562bae80b998e8918f820ce))

## [0.10.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.9.0...v0.10.0) (2026-10-23)


### ⚠ BREAKING CHANGES

* the text/plain body constructor `Body.Text{text}` is now `Body.Plain{text}` (body.text, body.encode and Ez.text_body are unchanged). `Step.step.sent` now takes `Result<(U32 & String) & List<&2, U32>, Unit>`, matching Base's new TCP.send. ezhttp now needs bend 2.0.38 or later.

### Features

* port to Bend 2.0.38 ([#31](https://github.com/Emerging-Patterns/ezhttp/issues/31)) ([dc80838](https://github.com/Emerging-Patterns/ezhttp/commit/dc80838d53e0aec692406f66f2a6d6c83e6e9b07))
* **url:** quote_path and quote_component percent-encoding (HTTP-URL) ([#30](https://github.com/Emerging-Patterns/ezhttp/issues/30)) ([c9bf37c](https://github.com/Emerging-Patterns/ezhttp/commit/c9bf37c0d279b6a2de88767f78da528e0b2339f8))

## [0.9.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.8.0...v0.9.0) (2026-10-23)


### Features

* **server:** IO handlers, and a failed connection no longer ends the server ([#28](https://github.com/Emerging-Patterns/ezhttp/issues/28)) ([92fec51](https://github.com/Emerging-Patterns/ezhttp/commit/92fec513772d23fe3f411ca0451b0836d543d4e4))

## [0.8.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.7.0...v0.8.0) (2026-09-30)


### ⚠ BREAKING CHANGES

* ezhttp's internal modules moved from ezhttp/ to src/, and the entry from ezhttp/main.bend to main.bend. Importers of main.bend by the package's hub name are unaffected; importers of any other module update the path, e.g. <hash>/http.bend becomes <hash>/src/http.bend.

### Features

* ez init's layout, main.bend at the root and modules under src/ ([#19](https://github.com/Emerging-Patterns/ezhttp/issues/19)) ([f1caaee](https://github.com/Emerging-Patterns/ezhttp/commit/f1caaee1dfe7d01903e67cc031973866aefb3783))

## [0.7.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.6.0...v0.7.0) (2026-09-29)


### ⚠ BREAKING CHANGES

* http.serve and http.serve_once (and server.listen, server.serve, server.once) take `host: String` before `port`, the address to bind, e.g. "127.0.0.1" for loopback or "0.0.0.0" for every interface. Replace `http.serve(handle, 8080, n)` with `http.serve(handle, "127.0.0.1", 8080, n)`. ezhttp now needs bend 2.0.32 or later.

### Features

* server takes the host to bind; bend 2.0.34 ([#17](https://github.com/Emerging-Patterns/ezhttp/issues/17)) ([f7158f9](https://github.com/Emerging-Patterns/ezhttp/commit/f7158f918f96035bd22825d11eea6200039d95dd))

## [0.6.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.5.0...v0.6.0) (2026-09-25)


### Bug Fixes

* bend 2.0.28 (wire effect registration, bench renames) ([#14](https://github.com/Emerging-Patterns/ezhttp/issues/14)) ([7225964](https://github.com/Emerging-Patterns/ezhttp/commit/72259648c1bd6f7e3c2afbba71d6d5a931323139))

## [0.5.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.4.0...v0.5.0) (2026-09-25)


### Bug Fixes

* **deps:** ezjson 1.1.0 from the hub ([#8](https://github.com/Emerging-Patterns/ezhttp/issues/8)) ([65980dc](https://github.com/Emerging-Patterns/ezhttp/commit/65980dc4a2068785cd5f23604a76e198ff96ac77))

## [0.4.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.3.0...v0.4.0) (2026-09-22)


### Features

* add fair client/server/load benches ([#5](https://github.com/Emerging-Patterns/ezhttp/issues/5)) ([5528439](https://github.com/Emerging-Patterns/ezhttp/commit/5528439a6788e2f491b2dca3dd8a3e5ac3ae51f8))

## [0.3.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.2.0...v0.3.0) (2026-09-22)


### Features

* deepen HTTP compliance laws ([#3](https://github.com/Emerging-Patterns/ezhttp/issues/3)) ([b1681a9](https://github.com/Emerging-Patterns/ezhttp/commit/b1681a9763f7549a73f97d5ce753db84e5ac3416))

## [0.2.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.1.0...v0.2.0) (2026-09-22)


### Features

* scaffold HTTP client and server ([#1](https://github.com/Emerging-Patterns/ezhttp/issues/1)) ([5777828](https://github.com/Emerging-Patterns/ezhttp/commit/5777828dc6362324b2f2d7cde3498c41aad27533))

## [0.1.0](https://github.com/Emerging-Patterns/ezhttp/compare/v0.1.0...v0.1.0) (2026-03-22)

### Features

* scaffold HTTP/1.1 client and server with shared message types and BYO JSON
