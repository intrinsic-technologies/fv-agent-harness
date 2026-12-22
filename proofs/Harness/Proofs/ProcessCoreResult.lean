import Harness.Proofs.ProcessCoreResume

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ProcessCore
open X86.Machine Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.Platform Harness.Spec.Runtime
open JobChannel.Startup JobChannel.Controller JobChannel.CoreTransfer JobChannel.Gate
open _root_.JobChannel.Harness (Pipe)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Core (CPU)

variable {r : KernelRun} {k n i j : Nat} {s origin : CPU} {d : Pipe}
  {known : Nat → Bool} {a : BitVec 64} {pre b : Bytes}

theorem no_nmi_on_call (kernel : Kernel) (cov : r.Covered (i+1))
    (call : Call large r.state 2 i) :
    ¬ NmiDeliveredAt r.env r.signals r.initial i := by
  intro hit
  obtain ⟨_,_,_,_,_,_,ip,_⟩ :=
    nmiReturns_at_two rfl kernel.ingress.robustness.interrupts.nmiReturns r.boot cov hit
  have diff : large.lstarRip ≠ Kernel.Spec.KernelLinkMap.pinned.nmiIretqPc := by decide
  exact diff (call.2.2.2.1.symm.trans ip)

theorem scalar_resume (kernel : Kernel) (cov : r.Covered (k+n))
    (view : CoreView r k n)
    (hi : j ≤ n) (call : Call large r.state 2 (k+i))
    (visit : ProcessView.Next r.state 2 (k+i) (k+j))
    (num : ProcessView.nr r.state (k+i) = scalar d.writes) :
    ProcessView.Registers r.state (k+i) (k+j) ∧ PreservedVectors (r.state (k+i)) (r.state (k+j)) := by
  have lt := visit.order
  apply view.scalarReturn (k+i) (k+j) (by omega) (by omega) visit call
    (no_nmi_on_call kernel (cov.mono (by omega)) call)
  rw [num]
  cases d <;> decide

section Calls
variable (kernel : Kernel) (first : FirstUser r.state k) (cov : r.Covered (k+n))
    (view : CoreView r k n)
    (h : Aligned known (r.state (k+i)) s)
    (req : Request origin d a s pre b)
    (sp : Window.Span Slot2.pages a.toNat (pre.length + b.length))
    (sep : d.writes = false → Virtual.Separate origin a (pre.length + b.length))
    (call : Call large r.state 2 (k+i))
    (ep : ProcessView.Endpoint r.state 2 (k+i) (Pipes.index d) d.writes)
include kernel first cov view h req sp sep call ep

theorem returning (hi : j ≤ n)
    (visit : ProcessView.Next r.state 2 (k+i) (k+j))
    (pc : (r.state (k+i+1)).cpu.GPR[1] = (r.state (k+i)).cpu.RIP + 2) :
    ∃ t xs, Core.Contact (Pipes.processTape r k) i j d xs ∧
      Core.Return d s t (r.state (k+j)).cpu.GPR[0] xs ∧ Aligned known (r.state (k+j)) t := by
  obtain ⟨who,hist,pipe⟩ := view.pipes
  have num := (h.scalar_call req).1
  have lt := visit.order
  obtain ⟨regs,fp⟩ := scalar_resume (d := d) kernel cov view hi call visit num
  have ok := view.checked kernel first
  have res := pipe 2 (k+i) (k+j) _ _ (by omega) (by omega) call visit num ep
  obtain ⟨xs,contact,ans⟩ := returned_contact kernel cov ok hist hi visit.start visit.away ep num
    (by omega) res
  suffices ∃ t, Core.Return d s t (r.state (k+j)).cpu.GPR[0] xs ∧
      Aligned known (r.state (k+j)) t by
    obtain ⟨t,ret,next⟩ := this
    exact ⟨t,xs,contact,ret,next⟩
  rcases ans with ⟨rfl,neg,keep⟩ | ⟨ne,count,fr,data,tick,_,_,copy⟩
  · have rc : Receipt d s (r.state (k+j)).cpu.GPR[0] [] :=
      ⟨.inl ⟨rfl,neg⟩,fun ne => (ne rfl).elim⟩
    refine rc.resumed h regs fp pc req sp sep ?_ ?_
    · exact ⟨keep.tables,keep.mappings,fun p hp _ => keep.bytes p hp (by simp)⟩
    · cases d <;> exact fun _ hi => False.elim (Nat.not_lt_zero _ hi)
  · have ptr : (r.state (k+i)).cpu.GPR[6] = gpr s 6 := h.regs.arg 6 (by decide)
    have cnt : (r.state (k+i)).cpu.GPR[2] = gpr s 2 := h.regs.arg 2 (by decide)
    have rc := h.mem.receipt req sp ptr cnt ne copy count
    rw [ptr] at fr data
    apply rc.resumed h regs fp pc req sp sep
    · cases wr : d.writes <;> simpa only [Virtual.buffer,wr,ite_true,Bool.false_eq_true,
        ↓reduceIte,List.length_nil] using fr
    · cases wr : d.writes with
      | true => intro _ lt; simp [Virtual.buffer,wr] at lt
      | false => simpa only [Virtual.buffer,wr,Bool.false_eq_true,↓reduceIte] using data wr

theorem awaiting (lo : i ≤ n) (away : Away r.state 2 (k+i) (k+n)) :
    Core.Unobserved (Pipes.processTape r k) i n ∨
      ∃ t xs v, Core.Contact (Pipes.processTape r k) i n d xs ∧ Core.Return d s t v xs := by
  obtain ⟨_,hist,_⟩ := view.pipes
  have ok := view.checked kernel first
  have user : User r.state (k+i) 2 := ⟨call.1,call.2.1⟩
  rcases pending_contact kernel cov ok hist (Nat.le_refl n) user away ep (h.scalar_call req).1 lo
    with blank | ⟨tick,_,_,xs,ne,contact,copy⟩
  · exact .inl blank
  have small : xs.length ≤ 4096 := by
    unfold Copied at copy
    dsimp only at copy
    unfold Rings.capacity at copy
    split at copy <;> have := copy.1 <;> omega
  have num : (BitVec.ofNat 64 xs.length).toNat = xs.length := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have rc := h.mem.receipt req sp (h.regs.arg 6 (by decide)) (h.regs.arg 2 (by decide)) ne copy num
  exact .inr ⟨_,xs,_,contact,rc.pending req sp sep⟩

end Calls

end JobChannel.HTTPS.Agent.ProcessCore
