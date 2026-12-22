import Harness.Proofs.ProcessResultsSpec

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessResults
open Spec.Headline Spec.Headline.ResultIO
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Next)
open JobChannel (Bytes)
open JobChannel.Harness JobChannel.HTTPS.Agent
open Spec.Headline.ResultIO (Event)

variable {r : KernelRun} {k n : Nat} {e : Event}

theorem file_call {a : Workspace.Attempt}
    (args : ToolIO.Arguments (r.state e.issue) 1 a.op)
    (origin : ToolIO.DescriptorOrigin r k e.issue 1 a.op)
    (next : Next r.state 1 e.issue e.resume) (hi : e.resume ≤ k+n)
    (outcome : ToolIO.Outcome r e.issue (k+n) 1 a)
    (regular : ¬ (a.op matches .exec ..)) :
    FileCall r k e a.op := by
  obtain ⟨t,lt,applied,ret⟩ := outcome.2 e.resume hi next
  have same := ret.resolve_left (fun h => regular h.1)
  refine ⟨args,origin,t,lt,applied,same.symm,?_⟩
  intro ok
  apply (outcome.1 t (by omega) applied).2.1
  rw [← same]
  exact ok

def chunkAt (r : KernelRun) (e : Event) (d : Fin 128) (u : Fin 256) : Bytes :=
  let m := fsRam r e.issue
  List.ofFn fun i : Fin (r.state e.resume).cpu.GPR[0].toNat =>
    KernelRamfs.byte m u (KernelRamfs.offset m d + i.val)

structure RegularRead (r : KernelRun) (k n : Nat) (e : Event) : Prop where
  lo : k ≤ e.issue
  hi : e.resume ≤ k+n
  next : Next r.state 1 e.issue e.resume
  entered : Transport.entered Spec.Runtime.large r.state e.issue 1
  file : FileCall r k e (.read 2 8192)
  regular : ∃ d u, ProcessView.Files.File (r.state e.issue) 1 (e.fd r) d u ∧
    KernelRamfs.kind (fsRam r e.issue) d = 1

theorem RegularRead.chunk (h : RegularRead r k n e)
    (physical : ToolIO.PhysicalReads r k n) (origins : ToolIO.ReadOrigins r k n)
    (ok : 0 ≤ e.code r) : ∃ data, Chunk r k e data := by
  obtain ⟨d,u,file,kind⟩ := h.regular
  have nr : (r.state e.issue).cpu.GPR[0] = 0 := BitVec.eq_of_toNat_eq h.file.1.1
  have lt := Nat.lt_of_lt_of_le h.next.order h.hi
  have read := physical _ _ _ _ h.lo lt h.entered nr file kind
  obtain ⟨⟨t,bound,applied,same⟩,res⟩ := read.2.2 e.resume h.hi h.next
  have bytes := res ok
  have source := (origins _ _ _ _ h.lo lt h.entered nr file).2 t
    (Nat.le_trans (Nat.le_of_lt bound) h.hi) applied (by rw [← same]; exact ok)
  rw [← same] at source
  refine ⟨chunkAt r e d u,?_,?_,d,u,file,bytes,?_⟩
  · simp only [chunkAt,List.length_ofFn,Event.code] at ok ⊢
    have bound := (r.state e.resume).cpu.GPR[0].isLt
    rw [BitVec.toInt_eq_toNat_cond] at ok ⊢
    split at ok <;> split <;> omega
  · intro i hi
    simp only [chunkAt,List.length_ofFn,List.getElem_ofFn] at hi ⊢
    exact (bytes.2.2 i hi).2
  · intro i hi
    simp only [chunkAt,List.length_ofFn,List.getElem_ofFn] at hi ⊢
    exact ⟨True.intro,source i hi⟩

end Harness.Proofs.ProcessResults
