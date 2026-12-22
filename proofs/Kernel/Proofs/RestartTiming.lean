import Kernel.Proofs.ProcessPipeVisitSchedule
import Kernel.Proofs.ProcessPipeCallAttribution
import Kernel.Proofs.ProcessRingsUser
import Kernel.Proofs.ProcessBoundary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVisit
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.Checked.Execution
open SlotModel.FsRecovery.Close (UsedAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 420000

namespace Restart
variable {e : PlatformEnv} {sig : SignalSchedule} {b x y : PlatformState}
  {k j l t n : Nat} {p : Rings.Pipe} {w : InitialWorld} {s r : TraceStates}

def Still (x y : PlatformState) : Prop :=
  ∀ (s : TraceStates) (t : Nat), s t = x → s (t+1) = y →
    ∀ p : Rings.Pipe, UsedAt x.cpu.external p → Rings.count s (t+1) p = Rings.count s t p

omit [Kernel.Proofs.NetworkConfig] in
theorem Still.rows (fr : Frame ProcessRings.RowByte x.cpu.external y.cpu.external) :
    Still x y := by
  rintro s t rfl rfl p _
  exact (ProcessRings.quiet_of_frame (s := s) (t := t) (p := p) fr).cnt

omit [Kernel.Proofs.NetworkConfig] in
theorem Still.files (fr : Frame Registry.fileBytes x.cpu.external y.cpu.external) : Still x y := by
  apply Still.rows
  refine fr.mono ?_
  intro q h
  unfold ProcessRings.RowByte at h
  exact .inr ⟨by omega,by omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Still.stable (hw : valid w)
    (fr : Frame (Resume.StableByte w) x.cpu.external y.cpu.external) : Still x y :=
  Still.files (fr.mono fun _ hp => Inputs.stable hw (Registry.PC.Journal.kept_input (.inr hp)))

structure Cut (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (l t : Nat) : Prop where
  inside : Inside e sig b l t
  change : ¬ Still (traceWith e sig b t) (traceWith e sig b (t+1))

omit [Kernel.Proofs.NetworkConfig] in
theorem cut (inside : Inside e sig b l t) (first : FirstUser (traceWith e sig b) k)
    (le : k ≤ t) (h : Rings.changed (traceWith e sig b) k (t-k) p) : Cut e sig b l t := by
  have lt : k < t := (Nat.eq_or_lt_of_le le).resolve_left fun eq =>
    inside.2 t inside.1 (Nat.le_refl _) (eq ▸ first.1)
  have live : Rings.live (traceWith e sig b) k p (t-k) := h.1.1
  have allocated : Rings.allocated (traceWith e sig b) t p = true := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (show t-k ≠ 0 by omega)
    rw [hd,Rings.live] at live
    rw [show k+d.succ = t by omega] at live
    exact live.2
  have used : UsedAt (traceWith e sig b t).cpu.external p := by
    have eq : Rings.base p = Transport.pipeAddr KernelLinkMap.pinned p.val := by
      unfold Rings.base Transport.pipeAddr
      rw [Nat.mul_comm]
    unfold Rings.allocated at allocated
    rw [eq] at allocated
    exact eq_of_beq allocated
  refine ⟨inside,fun fr => ?_⟩
  have ne := h.2
  rw [← Nat.add_assoc,Nat.add_sub_of_le le] at ne
  exact ne (fr (traceWith e sig b) t rfl rfl p used).symm

omit [Kernel.Proofs.NetworkConfig] in
theorem Cut.tail (h : Cut e sig b l t) (lo : l ≤ j) (hi : j ≤ t) : Cut e sig b j t :=
  ⟨⟨hi,fun r lower upper => h.inside.2 r (Nat.le_trans lo lower) upper⟩,h.change⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Cut.byChange {P : Check} {R : Resume.Post}
    (h : Cut e sig b l t) (plan : Resume.PlanCost e sig P n l x R)
    (quiet : ∀ {m a c o}, P m a c o → Still a c)
    (actual : traceWith e sig b l = x) (cov : CoveredPrefix e sig b l) :
    ∃ j y, l+n ≤ j ∧ j ≤ t ∧ Span e sig P l x j y ∧ traceWith e sig b j = y ∧ R j y := by
  have early {j y} (path : Span e sig P l x j y) : j ≤ t := by
    apply Nat.le_of_not_lt
    intro more
    exact h.change (quiet ((path.traced actual cov).2.2 t h.inside.1 more))
  rcases plan.until (Nat.le_succ_of_le h.inside.1) with ⟨j,y,path,lo,_,out⟩ | ⟨y,path⟩
  · exact ⟨j,y,lo,early path,path,(path.traced actual cov).2.1,out⟩
  exact (Nat.not_succ_le_self _ (early path)).elim

omit [Kernel.Proofs.NetworkConfig] in
theorem Cut.noUser (h : Cut e sig b l t) (lo : l ≤ j) (hi : j ≤ t)
    (actual : traceWith e sig b j = y) (user : y.cpu.CPL = 3) : False :=
  h.inside.2 j lo hi (by rw [actual]; exact user)

omit [Kernel.Proofs.NetworkConfig] in
private theorem liveOfPrefix (eq : ∀ i ≤ k+n, s i = r i)
    (live : Rings.live s k p n) : Rings.live r k p n := by
  induction n with
  | zero => exact True.intro
  | succ n ih =>
    unfold Rings.live at live ⊢
    refine ⟨ih (fun i le => eq i (by omega)) live.1,?_⟩
    unfold Rings.allocated
    rw [← eq _ (Nat.le_refl _)]
    exact live.2

omit [Kernel.Proofs.NetworkConfig] in
theorem changedOfPrefix (eq : ∀ i ≤ k+(n+1), s i = r i)
    (h : Rings.changed s k n p) : Rings.changed r k n p := by
  refine ⟨liveOfPrefix eq h.1,?_⟩
  unfold Rings.count
  rw [← eq (k+n) (by omega),← eq _ (Nat.le_refl _)]
  exact h.2

theorem checkedChange {wr : Bool} {xs : List UInt8}
    (boot : Booted pin w e b) (first : FirstUser (Execution.traceWith e sig b) k)
    (cov : Execution.CoveredPrefix e sig b (t+1))
    (commit : Commit (Execution.traceWith e sig b) k t p wr xs) :
    FirstUser (traceWith e sig b) k ∧ Rings.changed (traceWith e sig b) k (t-k) p := by
  have sim := ProcessBoundary.replay (sig := sig) boot
  have eq : ∀ j ≤ t+1, Execution.traceWith e sig b j = traceWith e sig b j :=
    fun _ hi => sim.state (cov.mono hi)
  have le := commit.1
  have checked : FirstUser (traceWith e sig b) k := by
    refine ⟨by rw [← eq k (by omega)]; exact first.1,?_⟩
    intro j lt
    rw [← eq j (by omega)]
    exact first.2 j lt
  exact ⟨checked,changedOfPrefix (fun j hj => eq j (by omega)) (ProcessPipeCall.changed commit.2)⟩
end Restart

end Kernel.Proofs.Direct.ProcessPipeVisit
