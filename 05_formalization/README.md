# Lean companion

The [central declaration](formal/PSDHighGirth/ManuscriptCentral.lean) states the inverse-order lower bound with all graph and approximation quantifiers. The [source declaration](formal/PSDHighGirth/ManuscriptSource.lean) expands the shifted matching matrix. Its shift is 1/2. The full interval of positive shifts is outside this verification.

The [statement index](../02_validation/MANUSCRIPT-COVERAGE.md) and [theorem map](THEOREM_MAP.md) explain the relation between the numbered statements and the Lean declarations. The [certificate](CERTIFICATE.json) identifies the exact inputs and logs. The [independent replay](../04_integrity/independent-replay/REBUILD_RECEIPT.json) checks compilation and axiom dependencies. The mathematical correspondence requires separate inspection.

The proof incorporates the credited [OpenAI sources](source-rank/) and [Paper II sources](source-paperii/). Their licenses, original files, and compatibility changes are included. See [source notices](../NOTICE.md), [verification scope](GATES.md), and [reproduction instructions](../03_reproducibility/README.md).
