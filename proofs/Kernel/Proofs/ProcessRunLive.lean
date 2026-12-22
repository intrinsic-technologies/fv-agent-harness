import Kernel.Proofs.ProcessRunChildVM

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Direct.Schedule (stackTF)
open Direct.UserImage (journal acceptable noMem)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
variable {b : PlatformState} {rs : Regs} {p c : Fin 16} {x z : View}
variable {D : Addr → Prop} {I : Resume.Post}

def ForkLive (w : InitialWorld) (rs : Regs) (p c : Fin 16) (x z : View) : Prop :=
  ∃ y t : View, y.ram = copyRam x.ram ∧ ForkScheduled rs p c y t ∧
    Direct.Matches t z ∧ Frame (Resume.StableByte w) t.ram z.ram

omit [Kernel.Proofs.NetworkConfig] in
theorem ForkLive.schedule (h : ForkLive w rs p c x z) : SysTransition.AtSchedule z := by
  obtain ⟨_,_,_,⟨_,_,s,_⟩,mt,_⟩ := h
  exact ⟨mt.pc.trans s.pc,by rw [mt.regs,s.sp],by rw [mt.regs,s.tf],
    (mt.mem.load (by direct_bounds)).trans s.ret⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ForkLive.installed (h : ForkLive w rs p c x z) (ok : acceptable (copyRam x.ram) p c) :
    memLoad z.ram (SysTransition.raxCell p) 64 = (memLoad z.ram (fieldAddr c 692) 32).setWidth 64 ∧
    memLoad z.ram (fieldAddr c 688) 32 = 1 ∧ memLoad z.ram (fieldAddr c 700) 32 = 2 ∧
    memLoad z.ram (fieldAddr c 704) 32 = 0 ∧ memLoad z.ram (fieldAddr c 708) 32 = 1 ∧
    memLoad z.ram (fieldAddr c 712) 32 = 1 := by
  obtain ⟨y,t,eq,r,mt,_⟩ := h
  rw [← eq] at ok
  have born := r.child ok
  have roles : Frame RoleBytes t.ram z.ram := mt.mem.mono fun _ hp => by unfold Inputs; have := role_workspace hp; grind
  have ret : memLoad z.ram (SysTransition.raxCell p) 64 = memLoad t.ram (SysTransition.raxCell p) 64 :=
    mt.mem.load ((SysTransition.rax_inside p).mono fun _ a => a.input)
  have rd (j : Nat) (lo : 688 ≤ j) (hi : j ≤ 712) :
      memLoad z.ram (fieldAddr c j) 32 = memLoad t.ram (fieldAddr c j) 32 :=
    roles.load (role_inside c lo hi)
  exact ⟨by rw [ret,rd 692 (by decide) (by decide),r.pid ok],
    (rd 688 (by decide) (by decide)).trans born.state,(rd 700 (by decide) (by decide)).trans born.uid,
    (rd 704 (by decide) (by decide)).trans born.net,(rd 708 (by decide) (by decide)).trans born.fs,
    (rd 712 (by decide) (by decide)).trans born.fork⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ForkLive.denied (h : ForkLive w rs p c x z) (bad : ¬acceptable (copyRam x.ram) p c) :
    memLoad z.ram (SysTransition.raxCell p) 64 = noMem ∧ Frame RoleBytes x.ram z.ram := by
  obtain ⟨y,t,eq,r,mt,_⟩ := h
  rw [← eq] at bad
  have fr : Frame RoleBytes x.ram y.ram := by rw [eq]; exact call_roles (call_frame _ _)
  obtain ⟨ax,roles⟩ := r.no_memory bad
  exact ⟨(mt.mem.load ((SysTransition.rax_inside p).mono fun _ a => a.input)).trans ax,
    (fr.trans roles).trans (mt.mem.mono fun _ hp => by unfold Inputs; have := role_workspace hp; grind)⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun
