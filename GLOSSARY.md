# C# → Lean verification

Formally verifying a pure subset of C# by translating annotated methods into Lean 4 and proving properties about them there.

## Language

### What gets verified

**Verified method**:
A C# method marked `[LeanVerify]`, which the tool translates into Lean and whose contracts must be proven.
_Avoid_: Lean method, proven method, annotated method

**Pure subset**:
The fragment of C# a verified method may use: the constructs the translator accepts and gives a faithful Lean meaning.
_Avoid_: Safe subset, supported C#

**Contract**:
A property of a verified method stated in C# (a precondition or a postcondition) that the tool must prove.
_Avoid_: Spec, assertion, annotation

### Proving

**Proof obligation**:
A Lean theorem the tool generates and that must be proven before a verified method counts as verified. It comes either from a contract or from an implicit safety condition such as no overflow.
_Avoid_: Goal, verification condition (VC), lemma

**Automatic discharge**:
Proving a proof obligation with built-in Lean automation and no user-written proof.
_Avoid_: Auto-proof, auto-verify

**Companion proof**:
A user-written Lean proof of a proof obligation that automatic discharge could not prove. It lives in a Lean file beside the C# source and is matched to its obligation by name.
_Avoid_: Manual proof, proof file, hand proof

### Semantics

**Faithful semantics**:
Translating C# so its Lean meaning matches its runtime behaviour exactly, including fixed-width overflow and truncating division.
_Avoid_: Precise mode, exact semantics

**Idealisation**:
An explicit opt-in that lets a verified method be reasoned about with mathematical integers. In return, the assumption it relies on (such as no overflow) becomes a proof obligation.
_Avoid_: Unchecked mode, math mode, assume
