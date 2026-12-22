import Kernel.Proofs.BootContinuationAttempt
import Kernel.Proofs.BootContinuationRecord

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot (Suffix)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {source tail : PlatformEnv} {s : GrubBoot.State}
  {x y : PlatformState} {u v l r : BusCpu} {original m n : Ram}

omit [Kernel.Proofs.NetworkConfig] in
private theorem copyWindow {P : Addr → Prop} (h : ∀ p, P p → ((peek m p).isSome ↔ (peek n p).isSome))
    (k : Nat) (bound : k ≤ 2^64) :
    ∃ z, SameBacking z n ∧ AgreeOutside P z n ∧ ∀ p : Addr, p.toNat < k → P p → peek z p = peek m p := by
  induction k with
  | zero => exact ⟨n,fun _ => Iff.rfl,fun _ _ => rfl,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
  | succ k ih =>
    obtain ⟨z,backing,outside,earlier⟩ := ih (by omega)
    let a := BitVec.ofNat 64 k
    have value : a.toNat = k := addr_nat (by omega)
    suffices ∃ t, SameBacking t n ∧ AgreeOutside P t n ∧
        (∀ p : Addr, p ≠ a → peek t p = peek z p) ∧ (P a → peek t a = peek m a) by
      obtain ⟨t,bt,ot,untouched,here⟩ := this
      refine ⟨t,bt,ot,?_⟩
      intro p lt hp
      by_cases eq : p = a
      · exact eq.symm ▸ here (eq ▸ hp)
      · have ne := mt addr_eq.mpr eq
        exact (untouched p eq).trans (earlier p (by omega) hp)
    by_cases ha : P a
    · have present := h a ha
      cases hv : peek m a with
      | none =>
        have no : ¬ (peek z a).isSome := fun yes => by
          have bad := present.mpr ((backing a).mp yes)
          rw [hv] at bad
          contradiction
        refine ⟨z,backing,outside,fun _ _ => rfl,fun _ => ?_⟩
        exact Option.not_isSome_iff_eq_none.mp no
      | some b =>
        have backed : (peek n a).isSome := present.mp (by rw [hv]; rfl)
        refine ⟨PhysicalMemory.write z a b,?_,?_,?_,fun _ => ?_⟩
        · intro p
          change (peek (PhysicalMemory.write z a b) p).isSome ↔ (peek n p).isSome
          rw [peek_write]
          split
          · next eq => subst p; exact iff_of_true rfl backed
          · exact backing p
        · exact fun p hp => (Frame.write (P := fun q => ¬ P q) z a b (fun h => h ha) p hp).trans
            (outside p hp)
        · intro p ne
          rw [peek_write,ite_eq_right (Ne.symm ne)]
        · rw [peek_write,ite_eq_left rfl]
    · exact ⟨z,backing,outside,fun _ _ => rfl,fun hp => (ha hp).elim⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Rel.mirror (rel : Rel w s original x y) (back : SameBacking m x.cpu.external)
    (outside : AgreeOutside (MmioMemory w) m x.cpu.external) :
    ∃ n, SameBacking n y.cpu.external ∧ AgreeOutside (MmioMemory w) n y.cpu.external ∧
      AgreeOn (DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w) m n := by
  have same : ∀ p, MmioMemory w p → ((peek m p).isSome ↔ (peek y.cpu.external p).isSome) := by
    intro p hp
    rw [← show peek x.cpu.external p = peek y.cpu.external p from rel.mem p (mmioDeclared hp)]
    exact back p
  obtain ⟨n,b,off,inside⟩ := copyWindow same (2^64) (Nat.le_refl _)
  refine ⟨n,b,off,?_⟩
  intro p hp
  by_cases io : MmioMemory w p
  · exact (inside p p.isLt io).symm
  · exact (outside p io).trans ((rel.mem p hp).trans (off p io).symm)

private def ramCpu (u : BusCpu) : X86.State Ram := {u with external := u.external.ram}

omit [Kernel.Proofs.NetworkConfig] in
private theorem projected (first : BusPair w s original u v) (second : BusPair w s original l r)
    (same : {ramCpu v with external := r.external.ram} = ramCpu r) :
    {ramCpu u with external := l.external.ram} = ramCpu l := by
  let copy := fun z : X86.State Ram =>
    {z with traceEventsRev := z.traceEventsRev ++ s.cpu.traceEventsRev, external := l.external.ram}
  have hx : {ramCpu u with external := l.external.ram} = copy (ramCpu v) := by
    unfold copy
    change {ramCpu u with external := l.external.ram} =
      {ramCpu v with traceEventsRev := v.traceEventsRev ++ s.cpu.traceEventsRev, external := l.external.ram}
    rw [← first.trace]
    exact congrArg (fun z : BusCpu => {z with external := l.external.ram}) first.cpu
  have hy : ramCpu l = copy (ramCpu r) := by
    change ramCpu l = {ramCpu r with traceEventsRev := r.traceEventsRev ++ s.cpu.traceEventsRev, external := l.external.ram}
    rw [← second.trace]
    exact congrArg (fun z : BusCpu => {z with external := l.external.ram}) second.cpu
  exact hx.trans ((congrArg copy same).trans hy.symm)

def Variants (w : InitialWorld) (s : GrubBoot.State) (original : Ram)
    (source tail : PlatformEnv) (x y : PlatformState) : Prop :=
  ∀ (m n : Ram) (status : UInt8), SameBacking n y.cpu.external →
    AgreeOutside (MmioMemory w) n y.cpu.external →
    AgreeOn (DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w) m n → AgreeOutside (DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w) m original →
    ∃ l r, @Uart.instruction (bindAt source x) {x.cpu with external := m} status = some (.next l) ∧
      @Uart.instruction (bindAt tail y) {y.cpu with external := n} status = some (.next r) ∧
      BusPair w s original l r

omit [Kernel.Proofs.NetworkConfig] in
theorem Rel.noMmio (rel : Rel w s original x y) (left : BusStep source x u)
    (right : BusStep tail y v) (bus : BusPair w s original u v)
    (again : Variants w s original source tail x y)
    (noRead : CpuNoMmioReads w tail y) : CpuNoMmioReads w source x := by
  obtain ⟨cpu,uart,first,all⟩ := noRead
  unfold Uart.runCpu at first
  rw [show @Uart.instruction (bindAt tail y) y.cpu (tail.uartStatus y.stepNum) =
    some (.next v) from right] at first
  obtain ⟨result,out⟩ := Prod.mk.inj first
  have eq : ramCpu v = cpu := StepResult.next.inj (Option.some.inj result)
  subst cpu uart
  refine ⟨ramCpu u,u.external.writesRev.reverse,?_,?_⟩
  · unfold Uart.runCpu
    rw [show @Uart.instruction (bindAt source x) x.cpu (source.uartStatus x.stepNum) =
      some (.next u) from left]
    rfl
  intro status m backing outside
  obtain ⟨n,b,off,agree⟩ := rel.mirror backing outside
  have orig : AgreeOutside (DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w) m original := fun p hp =>
    (outside p (fun io => hp (mmioDeclared io))).trans (rel.outside p hp)
  obtain ⟨l,r,hl,hr,pair⟩ := again m n status b off agree orig
  obtain ⟨other,replay,same,kept,unchanged⟩ := all status n b off
  unfold Uart.runCpu at replay
  rw [hr] at replay
  obtain ⟨res,log⟩ := Prod.mk.inj replay
  have otherEq : ramCpu r = other := StepResult.next.inj (Option.some.inj res)
  subst other
  refine ⟨ramCpu l,?_,projected bus pair same,?_,?_⟩
  · unfold Uart.runCpu
    rw [hl]
    exact Prod.ext rfl ((congrArg List.reverse pair.uart).trans
      (log.trans (congrArg List.reverse bus.uart.symm)))
  · intro p hp
    by_cases declared : DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p
    · exact (bus.mem p declared).trans ((kept p hp).trans (pair.mem p declared).symm)
    · exact (bus.outside p declared).trans (pair.outside p declared).symm
  · intro p io
    exact (pair.mem p (mmioDeclared io)).trans
      ((unchanged p io).trans (agree p (mmioDeclared io)).symm)

omit [Kernel.Proofs.NetworkConfig] in
theorem Rel.attemptOfVariants (rel : Rel w s original x y) (suffix : Suffix source tail s)
    (again : Variants w s original source tail x y) :
    Attempt w s original source tail x y := by
  obtain ⟨u,v,left,right,bus⟩ := again x.cpu.external y.cpu.external (tail.uartStatus y.stepNum)
    (fun _ => Iff.rfl) (fun _ _ => rfl) rel.mem rel.outside
  rw [← rel.status suffix] at left
  exact .inr ⟨u,v,left,right,bus,rel.noMmio left right bus again⟩

end Kernel.Proofs.Direct.BootPair
