import Kernel.Proofs.PrepMsrSequence
import Kernel.Proofs.PrepCertSafety

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepMsr
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.GrubBoot PrepJoin
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

structure Progress (w : InitialWorld) (l : Loader) (orig : Ram) (start : GrubBoot.State)
    (pc : Addr) (r : Registers) (z : Stable) (s : GrubBoot.State) : Prop where
  safe : PrepPlan.Safe w l orig s
  context : PrepNmi.Context false s.cpu
  ip : s.cpu.RIP = pc
  regs : s.cpu.GPR = r
  state : stablePart s.cpu = z
  vector : VectorBound s.cpu
  df : DirectionFlagClear s.cpu.RFLAGS
  pci : s.pci = start.pci
  frame : Frame (fun p => ¬ PrepNmi.Scratch false p) start.cpu.external s.cpu.external

variable {w : InitialWorld} {l : Loader} {orig : Ram} {start s t : GrubBoot.State}
variable {pc next : Addr} {r : Registers} {z : Stable} {op : Form} {f : Registers → Registers}
variable {n : Nat} {guard : Registers → Prop} {put : Cpu → Cpu}

omit [Kernel.Proofs.NetworkConfig] in
theorem Regular.df (reg : Regular op) (x : View) (q : Sample) :
    dfBit (op.eval x q).flags = dfBit x.flags := by
  cases reg <;> first | rfl | exact dfBit_store _ _

omit [Kernel.Proofs.NetworkConfig] in
theorem Control.flags (site : Control pc n guard put) (s : GrubBoot.State)
    (a : Option AsyncSignal) : (Control.out put n a s).cpu.RFLAGS = s.cpu.RFLAGS := by
  have same (x : Cpu) : (put (finishStep (prepared x n))).RFLAGS = x.RFLAGS := by
    cases site with
    | debug => rfl
    | msr m => cases m <;> rfl
  rcases a with _ | (_ | _) <;> exact same _

namespace Progress

theorem restored (cur : Progress w l orig start pc r z s) (hz : Canonical z)
    (res : PrepNmi.Restored false s t) (safe : PrepPlan.Safe w l orig t)
    (ctx : PrepNmi.Context false t.cpu) : Progress w l orig start pc r z t :=
  ⟨safe,ctx,res.ip.trans cur.ip,res.gpr.trans cur.regs,
    restored_state res cur.state hz.returned,resumed_vector res.exactCpu cur.vector,
    res.flags.symm ▸ cur.df,res.pci.trans cur.pci,cur.frame.trans res.frame⟩

theorem control (cur : Progress w l orig start pc r z s) (hz : Canonical z)
    (site : Control pc n guard put) (args : guard r)
    {e : PlatformEnv} {hw : Hardware} (a : Option AsyncSignal)
    (ready : letI := GrubBoot.bindings e hw s.pci s.index
             IRQ.Armed (raiseCpuSignal a s.cpu))
    (code : Immutable s.cpu.external) :
    PrepPlan.Move e hw a s (Control.out put n a s) ∧
      Progress w l orig start (pc + BitVec.ofNat 64 n) r (Control.update put z)
        (Control.out put n a s) := by
  letI := GrubBoot.bindings e hw s.pci s.index
  have armed : IRQ.Armed (raiseCpuSignal a s.cpu) := ready
  have fs : s.cpu.FS = mkNullSeg true := (congrArg (·.FS) cur.state).trans hz.fs
  have gs : s.cpu.GS = mkNullSeg true := (congrArg (·.GS) cur.state).trans hz.gs
  obtain ⟨regs,mem,_,_⟩ := site.preserved s a
  refine ⟨site.move a cur.ip (cur.regs.symm ▸ args) fs gs cur.context ready code,
    site.safe cur.ip armed.ready cur.safe,site.context cur.context a,site.next cur.ip armed.ready,
    regs.trans cur.regs,site.stable a cur.state hz,site.vector a cur.vector,?_,cur.pci,?_⟩
  · rw [site.flags]
    exact cur.df
  · rw [mem]
    exact cur.frame

theorem setup (cur : Progress w l orig start pc r z s) (hz : Canonical z)
    (site : Setup pc next op f) (ins : PrepCert.Site pc op) (a : Option AsyncSignal) (q : Sample)
    (book : residue t.cpu = op.book (PrepCert.erase (raiseCpuSignal a s.cpu)))
    (pci : t.pci = s.pci)
    (ok : PrepCert.Allowed (op.eval (PrepCert.project s.cpu) q).write)
    (real : PrepCert.Realizes (raiseCpuSignal a s.cpu) t.cpu (op.eval (PrepCert.project s.cpu) q)) :
    Progress w l orig start next (f r) z t := by
  obtain ⟨len,use,taken,eq⟩ := ins.book
  rw [eq] at book
  have effect := site.effects s.cpu.GPR s.cpu.RFLAGS s.cpu.external q
  rw [← cur.ip] at effect
  let d := op.eval (PrepCert.project s.cpu) q
  change d.pc = next ∧ d.regs = f s.cpu.GPR ∧ d.write = .none at effect
  obtain ⟨pc',regs',write⟩ := effect
  have text : inText d.pc := pc'.symm ▸ site.inside
  have permit : PrepCert.Permit w l d.write := by rw [write]; trivial
  refine ⟨real.safe cur.safe ok text permit,real.context ok (cur.context.raise a),
    real.pc.trans pc',real.regs.trans (regs'.trans (congrArg f cur.regs)),
    record_state (raised_state cur.state a) book hz.reset,
    record_vector (cur.vector.raise a) book,?_,pci.trans cur.pci,?_⟩
  · unfold DirectionFlagClear
    rw [real.flags,ins.df]
    exact cur.df
  · have mem : t.cpu.external = d.write.ram (raiseCpuSignal a s.cpu).external := real.ram
    rw [mem,write]
    rcases a with _ | (_ | _) <;> exact cur.frame

end Progress

end Kernel.Proofs.Direct.PrepMsr
