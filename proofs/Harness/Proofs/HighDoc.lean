import Harness.Proofs.HighDocPending
import Harness.Proofs.HighAtomSpec
import Harness.Proofs.HighCloseSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Transport (CertWalk SafeReturn)
open Doc
section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ]
    [Separate σ] [StackModel σ] {s : X86.State σ} {raw : Bytes} {i : Nat}

theorem loop_run (member : HighMember) (atom : HighAtom) (close : HighClose)
    (params : Doc.Params s raw) (safe : SafeReturn (stackTop s))
    {fuel : Nat} (bound : 65537 ≤ i+fuel) :
    Checked.Continues s raw i (Doc.loop raw.length fuel) := by
  induction fuel generalizing i with
  | zero =>
    intro t j book fs xs p _ _ _
    have := p.high
    omega
  | succ fuel ih =>
    have resume : Checked.Continues s raw (i+1) (Doc.loop raw.length fuel) := ih (i := i+1) (by omega)
    intro t j book fs xs p pos h walk
    have start := preparePending member params.constants p pos h safe walk
    rw [Doc.loop]
    dsimp only
    cases eq : nextKey raw.length xs fs with
    | none => rw [eq] at start; exact start
    | some r =>
      obtain ⟨key,tail⟩ := r
      rw [eq] at start
      obtain ⟨here,u,pu,wait,wu⟩ := start
      have result := atom params.constants pu here.valid safe wu
      dsimp only
      cases read : Doc.Atom.parse raw.length tail with
      | none => rw [read] at result; exact result
      | some o =>
        rw [read] at result
        obtain ⟨v,pv,wv⟩ := result
        have ok := Doc.Atom.sound here.valid (by have := here.len; omega) read
        exact close params resume here pv ok wait safe wv

end

theorem highDoc (member : HighMember) (atom : HighAtom) (close : HighClose) : HighDoc := by
  intro σ _ _ _ _ _ _ _ _ s t raw params p safe walk
  obtain ⟨u,pu,wu⟩ := Checked.beginDocument p walk
  unfold Doc.plan
  exact Checked.loop_run member atom close params safe (i := 1) (fuel := 65536) (by decide)
    (t := u) (j := 0) (book := Doc.emptyBook) (fs := []) (xs := raw)
    pu ⟨Nat.zero_add _,rfl,params.input.utf⟩ ⟨rfl,rfl⟩ wu

theorem documentBranch (member : HighEpilogue → HighMember) (atom : HighEpilogue → HighAtom)
    (close : HighEpilogue → HighClose) : DocumentBranch :=
  fun exit => highDoc (member exit) (atom exit) (close exit)

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
