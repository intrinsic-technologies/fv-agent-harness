import Kernel.Proofs.NicAdminSubmitBell
import Kernel.Proofs.RegistryPCFlowSites
import Kernel.Proofs.NicAdminStartSubmit
import Kernel.Proofs.NicAdminAqOwner
import Kernel.Proofs.NicAdminReturn
import Kernel.Proofs.NicExecDirectionRule

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 400000

nic_direction NicAdmin.Submit.putHeader
nic_direction NicAdmin.Submit.putOwner

end Kernel.Proofs.Direct.LoaderBoundary.Direction

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry FlowCert
open EntryRestore.Handoff (StringStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d z model : PlatformState} {s a ret : Addr} {h i j : Nat} {cmd : ByteArray}

theorem quietPreAq (pre : FlowCert.AdminQuiet b)
    (path : Span e sig (PC.protect (PreAq w e sig)) i b j c) : FlowCert.AdminQuiet c :=
  (pre.cover path (fun chk => chk.1.live.quiet.2.2) (fun chk => chk.1.retiredBar)).1

theorem quietGuarded (pre : FlowCert.AdminQuiet b)
    (path : Span e sig (PC.protect (Guarded w e sig)) i b j c) : FlowCert.AdminQuiet c :=
  quietPreAq (w := w) pre (path.map fun _ _ _ _ _ u => ⟨.inr (.inl u.1),u.2⟩)

theorem Opened.writeHeader (pre : Opened w e s a ret h cmd z b) (quiet : FlowCert.AdminQuiet b)
    (he : EnvValid c6iMetalLayout e) (hh : h < 13) (buf : Inside Workspace a 64)
    (top : a.toNat+64 ≤ 0x1240000) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 6 i b
      (fun _ c => StringStep b c ∧ BodyStart w e a h cmd b c) := by
  have cert := LoaderBoundary.Direction.Checked.NicAdmin.Submit.putHeader (x := view b)
    pre.pc hh pre.offset pre.tag pre.ptr buf top pre.opcode
  apply (StringStep.flow (i := i) (sig := sig) (FlowCert.adminPhase w) he pre.ready.toReady
    quiet pre.ready.dmaBacked cert.direction).history.weaken
  rintro k c ⟨path,_,str,live,_,back,x,out,mt,fr⟩
  exact ⟨str,pre.afterHeader buf path live back out mt fr (quietGuarded quiet path)⟩

theorem BodyEnd.writeOwner (pre : BodyEnd w e a h cmd b d) (quiet : FlowCert.AdminQuiet d)
    (he : EnvValid c6iMetalLayout e) (hh : h < 13) (buf : Inside Workspace a 64) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 4 i d
      (fun _ z => StringStep d z ∧ Posted w e h cmd b z) := by
  have cert := LoaderBoundary.Direction.Checked.NicAdmin.Submit.putOwner (x := view d)
    pre.pc hh pre.base pre.tag pre.ptr buf pre.flag
  apply (StringStep.flow (i := i) (sig := sig) (FlowCert.adminPhase w) he pre.ready.toReady
    quiet pre.ready.dmaBacked cert.direction).history.weaken
  rintro k z ⟨path,_,str,live,_,back,x,out,mt,fr⟩
  exact ⟨str,pre.afterOwner hh path live back out mt fr⟩

theorem Opened.post (pre : Opened w e s a ret h cmd z b) (quiet : FlowCert.AdminQuiet b)
    (he : EnvValid c6iMetalLayout e) (hh : h < 13) (buf : Inside Workspace a 64)
    (top : a.toNat+64 ≤ 0x1240000) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 85 i b
      (fun _ c => StringStep b c ∧ Posted w e h cmd b c) := by
  refine (pre.writeHeader quiet he hh buf top).bind (m := 79) ?_
  rintro k c ⟨left,start⟩
  refine (start.copy (i := k) (sig := sig) he buf).history.bind (m := 4) ?_
  rintro l d ⟨path,_,middle,body⟩
  exact (body.writeOwner (quietGuarded start.quiet path) he hh buf).weaken fun out =>
    ⟨left.trans (middle.trans out.1),out.2⟩

structure Call (w : InitialWorld) (e : PlatformEnv) (s a ret : Addr)
    (h : Nat) (cmd : ByteArray) (b : PlatformState) : Prop where
  ready : NicBar.Ready w e b
  slot : Slot s
  pc : b.cpu.RIP = 0x209d70
  sp : b.cpu.GPR[4] = s
  di : b.cpu.GPR[7] = a
  top : a.toNat+64 ≤ 0x1240000
  sep : s.toNat+8 ≤ a.toNat
  tail : memLoad b.cpu.external 0x62a9e0 16 = BitVec.ofNat 16 h
  bound : h < 13
  back : memLoad b.cpu.external s 64 = ret
  bytes : ∀ n, n < 64 → peek b.cpu.external (a + BitVec.ofNat 64 n) = some cmd[n]!

theorem Call.buffer (q : Call w e s a ret h cmd b) : Inside Workspace a 64 := by
  have lo : 0x1220000 ≤ s.toNat := by rcases q.slot with rfl | rfl | rfl <;> decide
  have := q.sep
  have := q.top
  exact ⟨by omega,by omega,fun _ hl hr => .inr (.inl ⟨by omega,by omega⟩)⟩

theorem Call.stage (q : Call w e s a ret h cmd b) (he : EnvValid c6iMetalLayout e)
    (quiet : FlowCert.AdminQuiet b) :
    Resume.PlanCost e sig (PC.protect (PreAq w e sig)) 110 i b
      (fun _ c => Staged w e s a ret h cmd b c) := by
  have start := openPlan (sig := sig) (i := i) he q.ready q.slot q.pc q.sp q.di q.top
    q.sep q.tail q.bound q.back q.bytes
  refine (start.history.map (Q := PC.protect (PreAq w e sig))
    (fun _ _ _ _ _ u => ⟨.inl u.1,u.2⟩)).bind (m := 85) ?_
  rintro k c ⟨path,_,pre⟩
  have opened := quietPreAq (w := w) quiet
    (path.map (Q := PC.protect (PreAq w e sig)) fun _ _ _ _ _ u => ⟨.inl u.1,u.2⟩)
  apply ((pre.post (sig := sig) (i := k) opened he q.bound q.buffer q.top).map
    (Q := PC.protect (PreAq w e sig)) (fun _ _ _ _ _ u => ⟨.inr (.inl u.1),u.2⟩)).weaken
  exact fun out => pre.stage q.slot quiet path out.1 out.2

end Kernel.Proofs.Direct.NicAdmin.Submit
