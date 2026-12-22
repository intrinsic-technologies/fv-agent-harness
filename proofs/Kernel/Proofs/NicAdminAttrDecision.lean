import Kernel.Proofs.NicAdminAttrUnicast
import Kernel.Proofs.NicAdminMacLoop
import Kernel.Proofs.EntryRestoreStringFlow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Attr.Validate
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec (GuardCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Spec.Guarantees.Definitions Registry
open EntryRestore.Handoff (StringStep)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i j n : Nat} {pc : Addr} {claim : Prop}

structure Walk (w : InitialWorld) (e : PlatformEnv) (b x : PlatformState) : Prop where
  ready : NicBar.Ready w e x
  keep : KeepsRegs [0,1] b.cpu.GPR x.cpu.GPR
  strings : StringStep b x
  frame : Frame (Resume.StableByte w) b.cpu.external x.cpu.external

structure Verdict (w : InitialWorld) (e : PlatformEnv) (b x : PlatformState) : Prop
    extends Walk w e b x where
  route : x.cpu.RIP = 0x209c19 ∨ x.cpu.RIP = 0x209a3d ∧
    b.cpu.GPR[0].setWidth 32 ≠ 0 ∧ w.deviceMac.isValidUnicast = true

theorem Walk.source (pre : Walk w e b x) (data : Mac.Copy.Source w b.cpu.external) :
    Mac.Copy.Source w x.cpu.external :=
  data.move pre.ready.cpu.world (pre.frame.mono fun _ hp => hp.1)

theorem Walk.advance (pre : Walk w e b x)
    (path : Span e sig (PC.protect (NicExec.Guarded w e sig)) i x j y)
    (str : StringStep x y) (live : Live.Ready w e y) {u : View}
    (done : CheckResult pc claim (view x) u) (mt : Matches u (view y))
    (fr : Frame (Resume.StableByte w) u.ram y.cpu.external) :
    Walk w e b y ∧ (y.cpu.RIP = 0x209c19 ∨ y.cpu.RIP = pc ∧ claim) := by
  rw [done.ram] at fr
  have quiet := path.map (Q := NicExec.Quiet w e sig) fun _ _ _ _ _ q => q.1.1
  have ready := ready_quiet pre.ready live quiet
    (fr.mono fun _ hp => Inputs.stable live.cpu.world (Inputs.tables hp))
  have regs : y.cpu.GPR = u.regs := mt.regs
  refine ⟨⟨ready,pre.keep.trans (by rw [regs]; exact done.keep),pre.strings.trans str,
    pre.frame.trans fr⟩,?_⟩
  exact done.route.imp (mt.pc.trans ·) (fun ok => ⟨mt.pc.trans ok.1,ok.2⟩)

theorem Walk.check (pre : Walk w e b x) (he : EnvValid c6iMetalLayout e)
    (cert : LoaderBoundary.Direction.Guard n (view x) (CheckResult pc claim (view x)))
    (next : ∀ {j y}, Walk w e b y → y.cpu.RIP = pc → claim →
      Resume.Plan e sig (PC.protect (NicExec.Guarded w e sig)) j y (fun _ => Verdict w e b)) :
    Resume.Plan e sig (PC.protect (NicExec.Guarded w e sig)) i x (fun _ => Verdict w e b) := by
  have plan := StringStep.guarded (i := i) (sig := sig) he pre.ready.toReady cert.direction
  refine plan.history.plan.bind ?_
  rintro j y ⟨path,_,str,live,u,done,mt,fr⟩
  obtain ⟨cur,rejected|⟨ip,ok⟩⟩ := pre.advance path str live done mt fr
  · exact .here ⟨cur,.inl rejected⟩
  · exact next cur ip ok

theorem Walk.scanPlan (pre : Walk w e b x) (he : EnvValid c6iMetalLayout e)
    (ip : x.cpu.RIP = 0x209a07) (bx : b.cpu.GPR[3] = 0x123fe98)
    (zero : b.cpu.GPR[14] = 0) (ax : b.cpu.GPR[0].setWidth 32 ≠ 0)
    (data : Mac.Copy.Source w b.cpu.external) :
    Resume.Plan e sig (PC.protect (NicExec.Guarded w e sig)) i x (fun _ => Verdict w e b) := by
  have cert := LoaderBoundary.Direction.Checked.NicAdmin.Attr.Validate.checkedScan (x := view x)
    ip ((pre.keep 3 (by decide) (by decide)).trans bx)
    ((pre.keep 14 (by decide) (by decide)).trans zero) (pre.source data)
  have plan := StringStep.guarded (i := i) (sig := sig) he pre.ready.toReady cert.direction
  refine plan.history.plan.bind ?_
  rintro j y ⟨path,_,str,live,u,⟨done,gone⟩,mt,fr⟩
  obtain ⟨cur,rejected|⟨test,_⟩⟩ := pre.advance path str live done mt fr
  · exact .here ⟨cur,.inl rejected⟩
  have z : w.deviceMac = PacketFilter.zeroMac → (view y).regs[0].setWidth 8 = 0 := by
    rw [mt.regs]
    exact gone
  refine cur.check he (LoaderBoundary.Direction.Checked.NicAdmin.Attr.Validate.nonzero (x := view y) test z) ?_
  intro k c mid next nz
  have group := LoaderBoundary.Direction.Checked.NicAdmin.Attr.Validate.groupBit (x := view c)
    next ((mid.keep 3 (by decide) (by decide)).trans bx) (mid.source data) nz
  exact mid.check he group fun post pc ok => .here ⟨post,.inr ⟨pc,ax,ok⟩⟩

theorem plan (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e b)
    (ip : b.cpu.RIP = 0x2099ce) (bx : b.cpu.GPR[3] = 0x123fe98)
    (zero : b.cpu.GPR[14] = 0)
    (source : b.cpu.GPR[0].setWidth 32 ≠ 0 → Mac.Copy.Source w b.cpu.external) :
    Resume.Plan e sig (PC.protect (NicExec.Guarded w e sig)) i b (fun _ => Verdict w e b) := by
  have start : Walk w e b b := ⟨ready,.refl _ _,⟨rfl,rfl⟩,.refl _⟩
  refine start.check he (LoaderBoundary.Direction.Checked.NicAdmin.Attr.Validate.status
    (x := view b) ip) ?_
  intro j c one pc ax
  refine one.check he (LoaderBoundary.Direction.Checked.NicAdmin.Attr.Validate.mtu (x := view c)
    pc ((one.keep 3 (by decide) (by decide)).trans bx)) ?_
  intro k d two phys _
  refine two.check he (LoaderBoundary.Direction.Checked.NicAdmin.Attr.Validate.physical (x := view d)
    phys ((two.keep 3 (by decide) (by decide)).trans bx)) ?_
  intro l f three virt _
  refine three.check he (LoaderBoundary.Direction.Checked.NicAdmin.Attr.Validate.virtualWidth (x := view f)
    virt ((three.keep 3 (by decide) (by decide)).trans bx)) ?_
  intro t g four flags _
  refine four.check he (LoaderBoundary.Direction.Checked.NicAdmin.Attr.Validate.features (x := view g)
    flags ((four.keep 3 (by decide) (by decide)).trans bx)) ?_
  intro _ _ last scanIp _
  exact last.scanPlan he scanIp bx zero ax (source ax)

end Kernel.Proofs.Direct.NicAdmin.Attr.Validate
