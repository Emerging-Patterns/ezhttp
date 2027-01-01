
Requests per second on one core of GitHub's runner (AMD EPYC 9V74), for the JSON routes of [web-frameworks](https://github.com/the-benchmarker/web-frameworks/blob/master/SCENARIO.md):

| | Dynamic routing | JSON serialization | JSON deserialization |
| :-- | --: | --: | --: |
| hyper (Rust) | 122,335 | 43,658 | 10,558 |
| net/http (Go) | 65,491 | 20,043 | 2,854 |
| node:http (Node.js) | 51,441 | 29,634 | 10,965 |
| **ezhttp (Bend)** | **43,460** | **9,129** | **2,159** |
| uvicorn (Python) | 41,642 | 17,951 | 6,669 |

