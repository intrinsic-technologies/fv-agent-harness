import Kernel.Proofs.NicExecAttrRequest
import Kernel.Proofs.EntryRestoreStringAdmin
import Kernel.Proofs.FlowCertProtectedPlans

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Features
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i j n h : Nat} {r : Regs} {p : Addr} {q : FlowCert.FeatureReq}

def Kept (w : InitialWorld) (p : Addr) : Prop :=
  Resume.StableByte w p ∧ ¬ Window 0x123fd58 0x108 p ∧ ¬ Window 0x62a9ec 4 p

omit [Kernel.Proofs.NetworkConfig] in
theorem Kept.tables (hw : valid w) (hp : BootPT.area p) : Kept w p := by
  refine ⟨Inputs.stable hw (Inputs.tables hp),?_⟩
  unfold BootPT.area at hp
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Kept.saved (hw : valid w) (hp : Window 0x123fe60 48 p) : Kept w p := by
  unfold Window at hp
  refine ⟨Inputs.stable hw (.inl (by unfold Workspace; omega)),?_⟩
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem tailFrame (hw : valid w) (fr : Frame (Kept w) b.cpu.external c.cpu.external) :
    memLoad c.cpu.external 0x62a9e0 16 = memLoad b.cpu.external 0x62a9e0 16 := by
  apply fr.load
  refine ⟨by decide,by decide,?_⟩
  intro a lo hi
  simp only [BitVec.reduceToNat] at lo hi
  refine ⟨Inputs.stable hw (.inl (by unfold Workspace; omega)),?_⟩
  unfold Window
  omega

structure SpanAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (r : Regs) (i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  path : Span e sig (PC.protect (Guarded w e sig)) i b j c
  strings : StringStep b c
  frame : Frame (Kept w) b.cpu.external c.cpu.external
  saved : NicAdmin.Attr.Saved r c.cpu.external

structure Sent (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (r : Regs) (h : Nat) (q : FlowCert.FeatureReq) (i : Nat) (b : PlatformState)
    (j : Nat) (c : PlatformState) : Prop extends SpanAt w e sig r i b j c where
  entry : FlowCert.FeatureEntry w e q b c
  call : NicAdmin.Submit.Call w e 0x123fd58 (bump q.src) q.ret h q.data c
  si : c.cpu.GPR[6] = q.dst
  dx : c.cpu.GPR[2] = 0xb2d05e00
  cx : c.cpu.GPR[1] = 0x17d78400
  bp : c.cpu.GPR[5] = 0x123fe80
  base : c.cpu.GPR[12] = b.cpu.GPR[12]
  r14 : c.cpu.GPR[14] = b.cpu.GPR[14]

theorem send (ready : NicBar.Ready w e b) (saved : NicAdmin.Attr.Saved r b.cpu.external)
    (tail : memLoad b.cpu.external 0x62a9e0 16 = BitVec.ofNat 16 h)
    (bound : h < 13) (stack : q.sp = 0x123fd58) (bp : q.bp = 0x123fe80)
    (lo : 0x123fd60 ≤ q.src) (hi : q.src+64 ≤ 0x123fe60)
    (plan : Resume.PlanCost e sig (PC.protect (Guarded w e sig)) n i b
      (fun _ c => FlowCert.FeatureEntry w e q b c)) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) n i b (Sent w e sig r h q i b) := by
  apply plan.history.weaken
  rintro j c ⟨path,_,entry⟩
  have hw := ready.cpu.world
  have frame : Frame (Kept w) b.cpu.external c.cpu.external := by
    apply entry.frame.mono
    intro a hp
    refine ⟨hp.1,?_⟩
    have outside := hp.2.1
    unfold Window at outside
    unfold FlowCert.FeatureReq.outside Window
    omega
  have guards : Span e sig (Guarded w e sig) i b j c := path.map fun _ _ _ _ _ edge => edge.1
  have post := readyAfter ready (guards.map fun _ _ _ _ _ edge => edge.1) entry.live
    (frame.mono fun _ => Kept.tables hw)
  have s : bump q.sp = 0x123fd58 := by rw [stack] <;> rfl
  have a : (bump q.src).toNat = q.src := addr_nat (by omega)
  refine ⟨⟨post,path,StringStep.feature guards entry,frame,
    saved.frame (frame.mono fun _ => Kept.saved hw)⟩,entry,
    ⟨post,.inl rfl,entry.pc,entry.sp.trans s,entry.rdi,?_,?_,
      (tailFrame hw frame).trans tail,bound,?_,?_⟩,
    entry.rsi,entry.dx,entry.cx,entry.bp.trans bp,
    entry.regs 12 (by decide) (by decide),entry.regs 14 (by decide) (by decide)⟩
  · rw [a]; omega
  · rw [a]; exact lo
  · rw [← s]; exact entry.ret.read
  · intro k hk
    have di : (view c).reg 7 = bump q.src := entry.rdi
    rw [← di]
    exact entry.command k hk

theorem getGroups (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x209a8e) (sp : b.cpu.GPR[4] = 0x123fd60) (bp : b.cpu.GPR[5] = 0x123fe80)
    (saved : NicAdmin.Attr.Saved r b.cpu.external) (tail : memLoad b.cpu.external 0x62a9e0 16 = 2) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 15 i b
      (Sent w e sig r 2 FlowCert.getGroupsReq i b) :=
  send ready saved tail (by decide) rfl rfl (by decide) (by decide)
    (FlowCert.getGroupsProtected he ready.toReady pc sp bp)

theorem setGroups (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x209b2a) (sp : b.cpu.GPR[4] = 0x123fd60) (bp : b.cpu.GPR[5] = 0x123fe80)
    (saved : NicAdmin.Attr.Saved r b.cpu.external) (tail : memLoad b.cpu.external 0x62a9e0 16 = 3)
    (ax : b.cpu.GPR[0] = 0x1f) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 17 i b
      (Sent w e sig r 3 FlowCert.setGroupsReq i b) :=
  send ready saved tail (by decide) rfl rfl (by decide) (by decide)
    (FlowCert.setGroupsProtected he ready.toReady pc sp bp ax)

theorem setMtu (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x209ba6) (sp : b.cpu.GPR[4] = 0x123fd60) (bp : b.cpu.GPR[5] = 0x123fe80)
    (saved : NicAdmin.Attr.Saved r b.cpu.external) (tail : memLoad b.cpu.external 0x62a9e0 16 = 4) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 17 i b
      (Sent w e sig r 4 FlowCert.setMtuReq i b) :=
  send ready saved tail (by decide) rfl rfl (by decide) (by decide)
    (FlowCert.setMtuProtected he ready.toReady pc sp bp)

end Kernel.Proofs.Direct.NicExec.Features
