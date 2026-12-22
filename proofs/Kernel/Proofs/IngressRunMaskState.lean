import Kernel.Proofs.IngressRunRejoin
import Kernel.Proofs.IngressRunComparing

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions IngressFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {x y a z l r b : PlatformState} {i : Nat} {o s u v : StepObs} {J : Strengthening}
  {op : Form} {pc : Addr}

inductive MaskPC (x y : PlatformState) : Prop where
  | start : x.cpu.RIP = 0x2097bd → maskAt (view x) = maskAt (view y) →
      (maskAt (view x) ≠ 0 → x.cpu.GPR[0] = y.cpu.GPR[0]) → MaskPC x y
  | test : x.cpu.RIP = 0x2097c0 → x.cpu.GPR[15] = 0 → MaskPC x y
  | branch : x.cpu.RIP = 0x2097c3 → x.cpu.RFLAGS = y.cpu.RFLAGS →
      condHolds 4 (StatusFlags.ofRFLAGS x.cpu.RFLAGS) = true → MaskPC x y
  | discard : x.cpu.RIP = 0x209810 → x.cpu.RFLAGS = y.cpu.RFLAGS → MaskPC x y

structure MaskState (w : InitialWorld) (e : PlatformEnv) (rx : Rx)
    (x y : PlatformState) : Prop where
  left : SlotModel.HighCert.Ready w e x
  right : SlotModel.HighCert.Ready w (withRx e rx) y
  lx : SlotModel.KernelState x
  ry : SlotModel.KernelState y
  aligned : Aligned x y
  same : x.cpu.RIP = y.cpu.RIP
  keep : KeepsRegs [0] x.cpu.GPR y.cpu.GPR
  atIp : MaskPC x y

theorem AtMask.state (h : AtMask w e rx sig b i x y) : MaskState w e rx x y :=
  ⟨h.left,h.right,h.lx,h.ry,h.aligned,h.ip.trans h.other.symm,h.keep,.start h.ip h.mask h.pass⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem MaskPC.text (h : MaskPC x y) : inText x.cpu.RIP := by
  cases h with
  | start ip _ _ | test ip _ | branch ip _ _ | discard ip _ =>
    rw [ip]; exact ⟨by decide,by decide⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem MaskPC.resume (h : MaskPC x y) (left : Matches (view x) (view l))
    (right : Matches (view y) (view r)) : MaskPC l r := by
  have lp : l.cpu.RIP = x.cpu.RIP := left.pc
  have lf : l.cpu.RFLAGS = x.cpu.RFLAGS := left.flags
  have rf : r.cpu.RFLAGS = y.cpu.RFLAGS := right.flags
  have lg : l.cpu.GPR = x.cpu.GPR := left.regs
  have rg : r.cpu.GPR = y.cpu.GPR := right.regs
  cases h with
  | start ip eq pass =>
    refine .start (lp.trans ip) ?_ ?_
    · rw [maskAt,maskAt,left.regs,right.regs]; exact eq
    · rw [maskAt,left.regs,lg,rg]; exact pass
  | test ip zero => exact .test (lp.trans ip) (by rw [lg,zero])
  | branch ip eq take => exact .branch (lp.trans ip) (lf.trans (eq.trans rf.symm)) (by rw [lf,take])
  | discard ip eq => exact .discard (lp.trans ip) (lf.trans (eq.trans rf.symm))

theorem MaskState.resume (h : MaskState w e rx x y)
    (p : SlotModel.KernelPause w e sig i x a l o u)
    (q : SlotModel.KernelPause w (withRx e rx) sig i y z r s v) : MaskState w e rx l r := by
  obtain ⟨hl,_,ml⟩ := (SlotModel.HighCert.phase p).resume h.left p.start
  obtain ⟨hr,_,mr⟩ := (SlotModel.HighCert.phase q).resume h.right q.start
  have lg : l.cpu.GPR = x.cpu.GPR := ml.regs
  have rg : r.cpu.GPR = y.cpu.GPR := mr.regs
  exact ⟨hl,hr,p.kernel h.lx,q.kernel h.ry,h.aligned.resume p q,
    ml.pc.trans (h.same.trans mr.pc.symm),by rw [lg,rg]; exact h.keep,h.atIp.resume ml.direct mr.direct⟩

def MaskResult (w : InitialWorld) (e : PlatformEnv) (rx : Rx) (l r : PlatformState) :=
  (CpuEq l r ∧ l.cpu.Event_Blocked.NMI_BLOCKED = false) ∨ MaskState w e rx l r

theorem MaskState.next (left : Issued w e sig i x l op) (right : Issued w (withRx e rx) sig i y r op)
    (book : residue l.cpu = residue r.cpu) (ip : l.cpu.RIP = r.cpu.RIP)
    (fl : l.cpu.RFLAGS = r.cpu.RFLAGS) (keep : KeepsRegs [0] l.cpu.GPR r.cpu.GPR)
    (more : MaskPC l r) : MaskResult w e rx l r := by
  have aligned : Aligned l r := by
    have eq := congrArg shadow book
    exact ⟨eq,congrArg clearStatusFlags fl⟩
  exact .inr ⟨left.ready,right.ready,left.state,right.state,aligned,ip,keep,more⟩

theorem MaskState.done (left : Issued w e sig i x l op)
    (book : residue l.cpu = residue r.cpu) (ip : l.cpu.RIP = r.cpu.RIP)
    (fl : l.cpu.RFLAGS = r.cpu.RFLAGS) (regs : l.cpu.GPR = r.cpu.GPR) :
    MaskResult w e rx l r :=
  .inl ⟨rejoin book ip regs fl,left.ready.free⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem regsEqual {rs ss : Regs} (keep : KeepsRegs [0] rs ss) (eq : rs[0] = ss[0]) :
    rs = ss := by
  apply Vector.ext
  intro j hj
  by_cases zero : j = 0
  · subst j; exact eq
  · exact (keep j hj (by simpa using zero)).symm

end Kernel.Proofs.Direct.RunIngress
