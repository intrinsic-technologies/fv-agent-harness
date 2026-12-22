import Kernel.Proofs.PrepPciPort
import Kernel.Proofs.PrepCertBoundary
import Kernel.Proofs.PrepJoinStage

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepPci
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.GrubBoot
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Ready (w : InitialWorld) (e : PlatformEnv) (l : Loader) (h : Hardware)
    (m : Ram) (s : GrubBoot.State) : Prop extends Maintained w l m s where
  boundary : PrepCert.Boundary e h s.cpu
  df : DirectionFlagClear s.cpu.RFLAGS
  flags : clearDirectionFlag (clearStatusFlags s.cpu.RFLAGS) = 2

structure Setup where
  w : InitialWorld
  e : PlatformEnv
  l : Loader
  h : Hardware
  m : Ram
  env : EnvValid c6iMetalLayout e
  contract : h.Contract

structure Cursor (g : Setup) (x : View) (p : Pci) (s : GrubBoot.State) : Prop where
  ready : Ready g.w g.e g.l g.h g.m s
  matchView : PrepCert.Matches x (PrepCert.project s.cpu)
  pci : s.pci = p

abbrev Post := View → Pci → Prop

def Finished (g : Setup) (Q : Post) (s : GrubBoot.State) : Prop :=
  ∃ x p, Q x p ∧ Cursor g x p s

def Block (g : Setup) (x : View) (p : Pci) (Q : Post) : Prop :=
  ∀ ⦃s⦄, Cursor g x p s →
    PrepJoin.Stage g.e g.h (PrepPlan.Safe g.w g.l g.m) s (Finished g Q)

variable {g : Setup} {x : View} {p r : Pci} {s t : GrubBoot.State}
variable {Q R : Post} {w : InitialWorld} {e : PlatformEnv} {l : Loader} {h : Hardware} {m : Ram}

theorem Block.done (post : Q x p) : Block g x p Q :=
  fun {_} start => .here start.ready.safe ⟨x,p,post,start⟩

theorem Block.bind (b : Block g x p Q) (next : ∀ {y r}, Q y r → Block g y r R) :
    Block g x p R := by
  intro s start
  apply (b start).bind
  rintro t ⟨y,r,post,actual⟩
  exact next post actual

theorem Block.weaken (b : Block g x p Q) (post : ∀ {y r}, Q y r → R y r) :
    Block g x p R :=
  b.bind fun out => Block.done (post out)

theorem Cursor.restore (pre : Cursor g x p s) (safe : PrepPlan.Safe g.w g.l g.m t)
    (hb : PrepCert.Boundary g.e g.h t.cpu) (ctx : PrepNmi.Context false t.cpu)
    (back : PrepNmi.Restored false s t) : Cursor g x p t := by
  refine ⟨⟨pre.ready.toMaintained.restore safe ctx back,hb,?_,?_⟩,
    pre.matchView.trans ⟨back.ip,back.gpr,back.flags,back.frame⟩,back.pci.trans pre.pci⟩
  · rw [back.flags]; exact pre.ready.df
  · rw [back.flags]; exact pre.ready.flags

theorem Ready.advance (pre : Ready w e l h m s) (post : Maintained w l m t)
    {a : Option AsyncSignal} (eq : fixedPart t.cpu = fixedPart (raiseCpuSignal a s.cpu))
    (ram : t.cpu.external = s.cpu.external) (flags : t.cpu.RFLAGS = s.cpu.RFLAGS) :
    Ready w e l h m t := by
  refine ⟨post,(pre.boundary.raise a).advance eq ?_ ?_,?_,?_⟩
  · rw [ram]
    exact pre.boundary.code
  · rw [ram,raised_ram]
    exact Frame.refl _
  · rw [flags]
    exact pre.df
  · rw [flags]; exact pre.flags

def Port.after (op : Port) (h : Hardware) (p : Pci) (x : View) : View :=
  {x with pc := op.next, regs := op.result h p x.regs}

def PaQuery.after (q : PaQuery) (x : View) (r : Cpuid.Registers) : View :=
  {x with pc := q.ip + 2, regs := answerRegs x.regs r}

theorem Cursor.port (pre : Cursor g x p s) (op : Port) (pc : x.pc = op.ip)
    (args : op.Args x.regs) (ok : op.Allowed g.h p r) (a : Option AsyncSignal)
    (clear : (raiseCpuSignal a s.cpu).Current_Event ≠ .NMI_Event) :
    ∃ t, PrepPlan.Move g.e g.h a s t ∧ Cursor g (op.after g.h p x) r t := by
  have b := pre.ready.boundary.raise a
  have regs : s.cpu.GPR = x.regs := pre.matchView.regs
  obtain ⟨t,move,out⟩ := op.move (h := g.h) (s := s) (r := r) g.e a
    (pre.matchView.pc.trans pc) (regs.symm ▸ args) (pre.pci.symm ▸ ok)
    (b.armed s.pci s.index clear) b.code b.vmx
  refine ⟨t,move,pre.ready.advance (out.maintain pre.ready.toMaintained)
    out.fixed out.ram out.flags,⟨out.pc,?_,out.flags.trans pre.matchView.flags,?_⟩,out.pci⟩
  · change t.cpu.GPR = op.result g.h p x.regs
    rw [out.regs,pre.pci,regs]
  · change Frame _ x.ram t.cpu.external
    rw [out.ram]
    exact pre.matchView.mem

theorem Cursor.cpuid (pre : Cursor g x p s) (q : PaQuery) (pc : x.pc = q.ip)
    (eax : x.regs[0].setWidth 32 = q.leaf) (a : Option AsyncSignal)
    (clear : (raiseCpuSignal a s.cpu).Current_Event ≠ .NMI_Event) :
    ∃ t, PrepPlan.Move g.e g.h a s t ∧
      ∃ r, q.Valid r ∧ Cursor g (q.after x r) p t := by
  have b := pre.ready.boundary.raise a
  have fix := pre.ready.fixed.raise a
  have regs : s.cpu.GPR = x.regs := pre.matchView.regs
  obtain ⟨t,move,out⟩ := q.move_disabled g.env g.h a s (pre.matchView.pc.trans pc)
    (by rw [regs]; exact eax) (b.armed s.pci s.index clear) b.vmx
    (.inr fix.cpuid_faulting) fix.cpuid_limit b.code
  obtain ⟨r,valid,ans⟩ := out.regs
  refine ⟨t,move,r,valid,pre.ready.advance (out.maintain pre.ready.toMaintained)
    out.fixed out.ram out.flags,⟨out.pc,?_,out.flags.trans pre.matchView.flags,?_⟩,
    out.pci.trans pre.pci⟩
  · change t.cpu.GPR = answerRegs x.regs r
    rw [ans,regs]
  · change Frame _ x.ram t.cpu.external
    rw [out.ram]
    exact pre.matchView.mem

end Kernel.Proofs.Direct.PrepPci
