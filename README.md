<!---
This file was generated from `meta.yml`, please do not edit manually.
Follow the instructions on https://github.com/coq-community/templates to regenerate.
--->
# Trocq

[![Contributing][contributing-shield]][contributing-link]
[![Code of Conduct][conduct-shield]][conduct-link]
[![Zulip][zulip-shield]][zulip-link]
[![DOI][doi-shield]][doi-link]


[contributing-shield]: https://img.shields.io/badge/contributions-welcome-%23f7931e.svg
[contributing-link]: https://github.com/coq-community/manifesto/blob/master/CONTRIBUTING.md

[conduct-shield]: https://img.shields.io/badge/%E2%9D%A4-code%20of%20conduct-%23f15a24.svg
[conduct-link]: https://github.com/coq-community/manifesto/blob/master/CODE_OF_CONDUCT.md

[zulip-shield]: https://img.shields.io/badge/chat-on%20zulip-%23c1272d.svg
[zulip-link]: https://coq.zulipchat.com/#narrow/stream/237663-coq-community-devs.20.26.20users


[doi-shield]: https://zenodo.org/badge/DOI/10.5281/zenodo.10492403.svg
[doi-link]: https://doi.org/10.5281/zenodo.10492403


**The usage of generative AI for producing contributions to Trocq is not permitted,
this applies to code, comments and reviews, and any such contribution will not be reviewed nor integrated.
We are not in favor of the usage of generative AI in our dependencies, and prefer LLM-free implementations when possible.**

Trocq is a modular parametricity plugin for Coq. It can be used to
achieve proof transfer by both translating a user goal into another,
related, variant, and computing a proof that proves the corresponding implication.

The plugin features a hierarchy of structures on relations, whose
instances are computed from registered user-defined proof via
parametricity. This hierarchy ranges from structure-less relations
to an original formulation of type equivalence. The resulting
framework generalizes [raw
parametricity](https://arxiv.org/abs/1209.6336), [univalent
parametricity](https://doi.org/10.1145/3429979) and
[CoqEAL](https://github.com/coq-community/coqeal), and includes them
in a unified framework.

The plugin computes a parametricity translation "à la carte", by
performing a fine-grained analysis of the requires properties for a
given proof of relatedness. In particular, it is able to prove
implications without resorting to full-blown type equivalence,
allowing this way to perform proof transfer without necessarily
pulling in the univalence axiom.

The plugin is implemented in Coq-Elpi and the code of the
parametricity translation is fairly close to a pen-and-paper
sequent-style presentation.

## Meta

- Author(s):
  - Samy Avrillon
  - Cyril Cohen (initial)
  - Enzo Crance (initial)
  - Lucie Lahaye
  - Assia Mahboubi (initial)
- Rocq-community maintainer(s):
  - Samy Avrillon ([**@MysaaJava**](https://github.com/MysaaJava))
  - Cyril Cohen ([**@CohenCyril**](https://github.com/CohenCyril))
  - Enzo Crance ([**@ecranceMERCE**](https://github.com/ecranceMERCE))
  - Lucie Lahaye ([**@lweqx**](https://github.com/lweqx))
  - Assia Mahboubi ([**@amahboubi**](https://github.com/amahboubi))
  - Tomas Vallejos ([**@Tvallejos**](https://github.com/Tvallejos))
- License: [GNU Lesser General Public License v3.0](LICENSE)
- Compatible Rocq/Coq versions: 9.0 and 9.1
- Additional dependencies:
  - [Coq-Elpi](https://github.com/LPCIC/coq-elpi)
- Rocq/Coq namespace: `Trocq`
- Related publication(s):
  - [Trocq: Proof Transfer for Free, With or Without Univalence](https://hal.science/hal-04177913/document) 
  - [Artifact Report: Trocq: Proof Transfer for Free, With or Without Univalence](https://hal.science/hal-04623207/document) 
  - [Trocq: Proof Transfer for Free, Beyond Equivalence and Univalence](https://hal.science/hal-05192017/document) 

## Building and installation instructions

Trocq is still a prototype. It is not yet packaged in Opam or Nix.

There are however three ways to experiment with it, all documented
in the [INSTALL.md file](INSTALL.md).

## Documentation

The usage of generative AI for producing contributions to Trocq is not permitted,
this applies to code, comments and reviews, and any such contribution will not be reviewed nor integrated.
We are not in favor of the usage of generative AI in our dependencies, and prefer LLM-free implementations when possible.

See the [tutorial](https://rocq-community.org/trocq/index.html#/quick-start) for concrete use cases.

In short, the plugin provides a tactic:
- `trocq` (without arguments) which attempts to run a translation on
  a given goal, using the information provided by the user with the
  commands described below.
- `trocq with R1 R2 ...` which works similarly to its argumentless counterpart
  except that it also uses translations associated to the relations `R1`,
  `R2`... ; see below regarding how to associated translations to a relation.
- `trocq to A` which attempts to translate the goal to a new goal `A`.
- `trocq to A with R1 R2` is a combination of the two options above

And some commands:
- `Trocq Use t` to use a translation `t` during the subsequent calls
  to the tactic `trocq`.
- `Trocq Register Univalence u` to declare a univalence axiom `u`.
- `Trocq Register Funext fe` to declare a function extensionality
  axiom `fe`.
- `Trocq RelatedWith R t1 t2 ...` to associate `t1`, `t2`, ... to `R`.
  Subsequent calls to `trocq with R` will be able to use the translations `t1`,
  `t2`, ...
- `Trocq Coercion "Off"|"On"` to enable or disable trocq being used as a fallback for Rocq's coercion.
- `Trocq Logging "off"|"info"|"debug"|"trace"` to set the verbosity level.
- `Trocq Usage` to print a small help message describing available trocq commands.
- `Trocq Print Translations` to print a list of all currently registered Trocq translations.
- `Trocq Print Translations G` prints the list of translations registered for a specific Gref `G`.
  it also prints all registered levels for each translation.
