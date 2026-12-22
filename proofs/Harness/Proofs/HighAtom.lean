import Harness.Proofs.HighAtomLaunch
import Harness.Proofs.HighAtomLiteral
import Harness.Proofs.HighAtomString
import Harness.Proofs.HighNumberSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
namespace AtomWalk
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open _root_.JobChannel.Harness.Tools (ws)
open Transport (CertWalk CertCursor SafeReturn)
open Doc
open Doc.Atom (Branch destination letters wordBytes postPlain)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
  [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {n i j d : Nat} {xs : Bytes} {b : UInt8}
variable [Separate σ] [StackModel σ]

theorem dispatch (exit : HighEpilogue) (call : HighQuoteCall) (numeric : HighNumber)
    (ro : Constants s.external)
    (p : Branch s t (destination b) n i j d b xs) (valid : text (b::xs) = true)
    (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) :
    ReadResult s t n i j (Doc.Atom.parse n (b::xs)) := by
  unfold destination at p
  rw [Doc.Atom.parse]
  by_cases quote : b = 34
  · rw [ite_eq_left quote] at p ⊢
    subst b
    exact stringBranch call ro p valid exit safe walk
  rw [ite_eq_right quote] at p ⊢
  by_cases arr : b = 91
  · rw [ite_eq_left arr] at p ⊢
    exact openContainer (kind := 2) ro p (.inr rfl) walk
  rw [ite_eq_right arr] at p ⊢
  by_cases obj : b = 123
  · rw [ite_eq_left obj] at p ⊢
    exact openContainer (kind := 1) ro p (.inl rfl) walk
  rw [ite_eq_right obj] at p ⊢
  by_cases kw : b = 102 ∨ b = 110 ∨ b = 116
  · rw [ite_eq_left kw] at p ⊢
    have run := keyword ro p kw exit safe walk
    cases eq : letters (wordBytes b) (b::xs) with
    | none => rw [eq] at run; exact run
    | some tail =>
      rw [eq] at run
      obtain ⟨u,pu,tag,diff,cu⟩ := run
      exact ⟨u,postPlain p.saved pu tag diff rfl,cu⟩
  rw [ite_eq_right kw] at p ⊢
  have run := numeric (s := s) (t := t) (b := b) (xs := xs) (n := n) (i := i) (j := j)
    (d := d) ro (by simpa only [List.head?_cons,Option.some.injEq] using p) safe walk
  cases eq : Number.scan (b::xs) with
  | none => rw [eq] at run; exact run
  | some r =>
    obtain ⟨kind,len⟩ := r
    rw [eq] at run
    obtain ⟨u,pu,tag,diff,cu⟩ := run
    exact ⟨u,postPlain p.saved pu tag diff rfl,cu⟩

end AtomWalk

theorem highAtom (exit : HighEpilogue) (call : HighQuoteCall) (numeric : HighNumber) :
    HighAtom := by
  intro σ _ _ _ _ _ _ _ _ s t n i j d xs ro p valid safe walk
  have start := AtomWalk.launch p exit safe walk
  cases xs with
  | nil => exact start
  | cons b tail =>
    obtain ⟨u,pu,diff,cu⟩ := start
    have post := AtomWalk.dispatch exit call numeric ro pu valid safe cu
    cases eq : Doc.Atom.parse n (b::tail) with
    | none => rw [eq] at post; exact post
    | some o =>
      rw [eq] at post
      obtain ⟨v,pv,cv⟩ := post
      exact ⟨v,Doc.Atom.transfer pu.saved diff pv,cv⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
