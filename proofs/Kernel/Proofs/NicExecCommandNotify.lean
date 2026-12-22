import Kernel.Proofs.NicExecCommandState

namespace Kernel.Proofs.Direct.NicExec.Admin
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open NicAdmin FlowCert NicBar
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {cfg : Ena.Config} {m n : Ram} {s a t : Kernel.Proofs.Checked.Ena.Step cfg m} {d z : Ena.Device}
  {h : Nat}

theorem Inactive.effect (p : Inactive d) (h : Nat) (free : d.ctrl.adminTail = none) :
    Inactive (Admin.effect h d) ∧ (Admin.effect h d).ctrl.adminTail = none := by
  unfold Admin.effect
  split <;> exact ⟨⟨p.read,p.tail,p.pending,p.pool,p.receive⟩,free⟩

theorem completed (i : Ena.Input) (silent : Inactive d) (free : d.ctrl.adminTail = none)
    (pre : LayoutAt h d) (lo : 2 ≤ h) (hi : h < 10)
    (done : z = completedDevice (if i.adminError != 0 then d else effect h d) i (h+1))
    (reply : z.ctrl.failed = false → payload h m) : Tracking h z m := by
  have staged := pre.staged lo hi i done
  have goal := (pre.next lo hi).published i (h+1)
  obtain ⟨quiet,idle⟩ := silent.effect h free
  subst z
  by_cases err : (i.adminError != 0) = true
  · have code : i.adminError.toNat ≠ 0 :=
      fun eq => (bne_iff_ne.mp err) (UInt8.toNat_inj.mp eq)
    have bad : rejected i i.adminError.toNat = true := by simp [rejected,code]
    simp only [ite_eq_left err,completedDevice,bad,ite_true] at staged ⊢
    exact ⟨⟨silent.read,silent.tail,silent.pending,silent.pool,silent.receive⟩,
      .inr ⟨rfl,free,staged,fun impossible => by cases impossible⟩⟩
  · cases reject : rejected i i.adminError.toNat
    · simp only [ite_eq_right err,completedDevice,reject,Bool.false_eq_true,ite_false] at goal staged reply ⊢
      exact ⟨⟨quiet.read,quiet.tail,quiet.pending,quiet.pool,quiet.receive⟩,
        .inr ⟨rfl,idle,staged,fun ok => ⟨goal,reply ok⟩⟩⟩
    · simp only [ite_eq_right err,completedDevice,reject,ite_true] at staged ⊢
      exact ⟨⟨quiet.read,quiet.tail,quiet.pending,quiet.pool,quiet.receive⟩,
        .inr ⟨rfl,idle,staged,fun impossible => by cases impossible⟩⟩

theorem notify (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (regs : AdminRegs cfg s.ram) (lo : 2 ≤ h) (hi : h < 10)
    (head : s.nic.adminHead = h) (clean : s.nic.ctrl.failed = false)
    (quiet : Inactive s.nic) (free : s.nic.ctrl.adminTail = none)
    (pre : LayoutAt h s.nic) (credit : h = 4 → s.nic.ctrl.credits = 16)
    (bytes : AqBytes s.ram h (wire h (request h))) (zero : h = 9 → RssZero s.ram) :
    let t := adminNotify i s (h+1)
    Tracking h t.nic t.ram := by
  dsimp only
  have heads : h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 ∨ h = 9 := by omega
  rcases heads with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨dev,data⟩ := getGroupsNotify s i dma regs head pre.ready clean
      (pre.fresh (by decide)) pre.openAQ bytes
    refine completed i quiet free pre lo hi ?_ data
    change _ = completedDevice (if i.adminError != 0 then s.nic else s.nic) i 3
    rw [ite_self]
    exact dev
  · exact completed i quiet free pre lo hi (setGroupsNotify s i dma regs head pre.ready clean pre.openAQ bytes)
      (fun _ => True.intro)
  · exact completed i quiet free pre lo hi
      (setMtuNotify s i dma regs head pre.ready clean (credit rfl) pre.openAQ bytes) (fun _ => True.intro)
  · obtain ⟨dev,data⟩ := txCqNotify s i dma regs head pre.ready clean pre.tx quiet.pending
      pre.host pre.rx pre.extra pre.openAQ bytes
    exact completed i quiet free pre lo hi dev data
  · obtain ⟨dev,data⟩ := txSqNotify s i dma regs head pre.ready clean pre.tx pre.host pre.openAQ bytes
    exact completed i quiet free pre lo hi dev data
  · obtain ⟨dev,data⟩ := rxCqNotify s i dma regs head pre.ready clean pre.rx
      pre.host pre.tx pre.extra pre.openAQ bytes
    exact completed i quiet free pre lo hi dev data
  · obtain ⟨dev,data⟩ := rxSqNotify s i dma regs head pre.ready clean pre.rx pre.host pre.openAQ bytes
    exact completed i quiet free pre lo hi dev data
  · exact completed i quiet free pre lo hi
      (rssNotify s i dma regs head pre.ready clean pre.openAQ bytes (zero rfl)) (fun _ => True.intro)

end Kernel.Proofs.Direct.NicExec.Admin
