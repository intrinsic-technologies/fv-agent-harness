import Kernel.Proofs.FlowCertTransportEarlyHostShutdown
import Kernel.Proofs.NicAdminAttrCases

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open NicAdmin NicAdmin.Attr.Validate RunGuardCold
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 400000

early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Attr.Validate.status
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Attr.Validate.mtu
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Attr.Validate.physical
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Attr.Validate.virtualWidth
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Attr.Validate.features
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Attr.Validate.checkedScan
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Attr.Validate.nonzero
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Attr.Validate.groupBit

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {pc : Addr} {claim : Prop}

theorem attrCheckKept (pre : Walk w e b x) (he : EnvValid c6iMetalLayout e)
    (cert : DirGuard n (view x) (CheckResult pc claim (view x)))
    (next : ∀ {j y}, Walk w e b y → y.cpu.RIP = pc → claim →
      Resume.Plan e sig (Kept (NicExec.Guarded w e sig)) j y (fun _ => Verdict w e b)) :
    Resume.Plan e sig (Kept (NicExec.Guarded w e sig)) i x (fun _ => Verdict w e b) := by
  have plan := guarded (i := i) (sig := sig) he pre.ready.toReady cert.direction
  refine (pcHistory plan).plan.bind ?_
  rintro j y ⟨path,_,str,live,u,done,mt,fr⟩
  obtain ⟨cur,rejected|⟨ip,ok⟩⟩ := pre.advance path str live done mt fr
  · exact .here ⟨cur,.inl rejected⟩
  · exact next cur ip ok

theorem attrScanKept (pre : Walk w e b x) (he : EnvValid c6iMetalLayout e)
    (ip : x.cpu.RIP = 0x209a07) (bx : b.cpu.GPR[3] = 0x123fe98)
    (zero : b.cpu.GPR[14] = 0) (ax : b.cpu.GPR[0].setWidth 32 ≠ 0)
    (data : Mac.Copy.Source w b.cpu.external) :
    Resume.Plan e sig (Kept (NicExec.Guarded w e sig)) i x (fun _ => Verdict w e b) := by
  have cert := Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Attr.Validate.checkedScan (x := view x)
    ip ((pre.keep 3 (by decide) (by decide)).trans bx)
    ((pre.keep 14 (by decide) (by decide)).trans zero) (pre.source data)
  have plan := guarded (i := i) (sig := sig) he pre.ready.toReady cert.direction
  refine (pcHistory plan).plan.bind ?_
  rintro j y ⟨path,_,str,live,u,⟨done,gone⟩,mt,fr⟩
  obtain ⟨cur,rejected|⟨test,_⟩⟩ := pre.advance path str live done mt fr
  · exact .here ⟨cur,.inl rejected⟩
  have z : w.deviceMac = PacketFilter.zeroMac → (view y).regs[0].setWidth 8 = 0 := by
    rw [mt.regs]
    exact gone
  refine attrCheckKept cur he (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Attr.Validate.nonzero (x := view y) test z) ?_
  intro k c mid next nz
  have group := Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Attr.Validate.groupBit (x := view c)
    next ((mid.keep 3 (by decide) (by decide)).trans bx) (mid.source data) nz
  exact attrCheckKept mid he group fun post pc ok => .here ⟨post,.inr ⟨pc,ax,ok⟩⟩

theorem validationKept (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e b)
    (ip : b.cpu.RIP = 0x2099ce) (bx : b.cpu.GPR[3] = 0x123fe98)
    (zero : b.cpu.GPR[14] = 0)
    (source : b.cpu.GPR[0].setWidth 32 ≠ 0 → Mac.Copy.Source w b.cpu.external) :
    Resume.Plan e sig (Kept (NicExec.Guarded w e sig)) i b (fun _ => Verdict w e b) := by
  have start : Walk w e b b := ⟨ready,.refl _ _,⟨rfl,rfl⟩,.refl _⟩
  refine attrCheckKept start he (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Attr.Validate.status
    (x := view b) ip) ?_
  intro j c one pc ax
  refine attrCheckKept one he (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Attr.Validate.mtu (x := view c)
    pc ((one.keep 3 (by decide) (by decide)).trans bx)) ?_
  intro k d two phys _
  refine attrCheckKept two he (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Attr.Validate.physical (x := view d)
    phys ((two.keep 3 (by decide) (by decide)).trans bx)) ?_
  intro l f three virt _
  refine attrCheckKept three he (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Attr.Validate.virtualWidth (x := view f)
    virt ((three.keep 3 (by decide) (by decide)).trans bx)) ?_
  intro t g four flags _
  refine attrCheckKept four he (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Attr.Validate.features (x := view g)
    flags ((four.keep 3 (by decide) (by decide)).trans bx)) ?_
  intro _ _ last scanIp _
  exact attrScanKept last he scanIp bx zero ax (source ax)

theorem validateKept (h : AttrReply w e sig b x l d u a) (hb : Booted pin w e b) :
    Resume.Plan e sig (Kept (NicExec.Quiet w e sig)) u a (fun j c =>
      Attr.Validate.Verdict w e a c ∧ Span e sig (PC.protect (NicExec.Guarded w e sig)) u a j c) := by
  obtain ⟨pc,_,bx,zero,_⟩ := h.fields
  have plan := validationKept (sig := sig) (i := u) hb.2.1 h.caller.ready pc bx zero
    (fun ok => (h.accepted ok).2.2.2.2)
  have logged := BootPair.planPairedWith (w := w)
    (H := Span e sig (PC.protect (NicExec.Guarded w e sig)) u a) plan (.zero _ _)
    (fun edge step path => ⟨step.logged.1.modelReplay,path.snoc edge step.logged⟩)
  exact logged.map fun _ _ _ _ _ s => s.1.relabel s.1.logged.1.1

end Kernel.Proofs.Direct.NetRun.Early
