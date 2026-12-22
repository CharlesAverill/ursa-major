# Files not under the MIT license

These files are copied or adapted from CompCert, CompCertO, or CompCertOC, and stay under [their license](../compcertoc/LICENSE):

| File | Adapted from |
| --- | --- |
| `theories-oc/HWInlineproof.v` | `concur/InliningproofC.v` |
| `theories/OpenSmallstep.v` | `common/Smallstep.v` |
| `theories/OpenLinking.v` | `common/SmallstepLinking.v` |
| `theories/LanguageInterface.v` | `common/LanguageInterface.v` |
| `theories/UrsaCompiler.v`, `theories-oc/UrsaCompiler.v` | parts of `driver/Compiler.v` |
| `theories-oc/UrsaFrontOC.v`, `theories-oc/UrsaFastEnd.v` | parts of `driver/Compiler.v` |
| `theories-oc/UrsaBackOC.v` | parts of `driver/Compiler.v`, `concur/Composition.v` |
| `theories-oc/UrsaTyping.v` | parts of `backend/RTLtyping.v` |

`tests/fuzz/patches/tacle-bench.patch` modifies [TACLeBench](https://github.com/tacle/tacle-bench) and follows its licenses.
