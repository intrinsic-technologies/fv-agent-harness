import Kernel.Proofs.DmaRunDestroyPollStep
import Kernel.Proofs.SysCallAdminReplySites

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b c : PlatformState} {pc : Addr} {op : Form} {z : View} {h : Nat}

theorem pollProbeAt (site : HighCert.Site (fun _ => True) pc op) (handler : KernelHandler w e sig)
    (ready : HighCert.Ready w e b) (state : KernelState b) (ip : b.cpu.RIP = pc)
    (g : ∀ a : PlatformState, HighCert.Ready w e a → (view a).regs = (view b).regs →
      op.guard (view a))
    (none : ∀ x s, (op.eval x s).write = .none) (operand : AdminOperand op)
    (hx : pc ≠ KernelLinkMap.pinned.execCloexecPc := by decide)
    (hr : pc ≠ KernelLinkMap.pinned.rxCopyEntryPc := by decide)
    (mx : ∀ t, (op.book t).MXCSR = t.MXCSR := by intro t; rfl) :
    Resume.PlanCost e sig (PollTick w e sig) 1 k b (fun l c => HighCert.Ready w e c ∧
      KernelState c ∧ Kept b c ∧ DataKept b c ∧ ∃ a s,
        Direct.HighCert.Matches (fun _ => False) (view b) (view a) ∧
        Direct.HighCert.Matches (fun _ => False) ((op.eval (view a) s).apply (view a)) (view c) ∧
        ∃ t, Span e sig (DmaRun.AcqCheck e sig) k b t a ∧
          Span e sig (DmaRun.AcqCheck e sig) t a l c) := by
  have text : inText b.cpu.RIP := ip ▸ site.bytes.1
  refine Live.single (G := Resume.Eligible sig)
    (I := fun j a => Span e sig (HighCert.KernelPauseStep w e sig) k b j a ∧ HighCert.Ready w e a ∧
        KernelState a ∧ Kept b a ∧ DataKept b a ∧
        Direct.HighCert.Matches (fun _ => False) (view b) (view a) ∧
        Frame (Resume.StableByte w) b.cpu.external a.cpu.external)
    ⟨.zero _ _,ready,state,.refl _,.refl _,.refl _,.refl _⟩ ?_ ?_
  · rintro j a _ _ ⟨path,ha,sa,kept,data,mt,_⟩ blocked
    have raised := ha.raise (sig j)
    have clear : ¬ Resume.Pending (raiseSignal (sig j) a) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have ipa : a.cpu.RIP = pc := mt.pc.trans ip
    obtain ⟨c,o,t⟩ := sample site ha clear ipa (g a ha mt.regs) (fun s => none _ s)
    obtain ⟨rc,kc,dc,cs,ss,carry⟩ := t.after
    have kst : KernelState c := ⟨by rw [cs]; exact sa.cs,by rw [ss]; exact sa.ss,dc.segments sa.data⟩
    have check : PollTick w e sig j a c o :=
      .inr (.inr ⟨pc,op,t,hx,hr,mx,sa.segments,operand⟩)
    exact ⟨c,o,t.edge,check,
      ⟨rc,kst,kept.trans kc,data.trans dc,a,_,mt,t.result,j,
        path.map fun _ _ _ _ _ q => DmaRun.AcqCheck.kernel (w := w) (.inl q.slot),
        .snoc (.zero _ _) t.edge check.acq⟩,carry⟩
  · rintro j a _ _ ⟨path,ha,sa,kept,data,mt,hf⟩ go
    have ipa : a.cpu.RIP = b.cpu.RIP := mt.pc
    have atPc : a.cpu.RIP = pc := ipa.trans ip
    obtain ⟨d,c,o,r,p⟩ := handler ha.toReady sa.segments (ipa.symm ▸ text) go
    obtain ⟨post,keep,res⟩ := (HighCert.phase p).resume ha sa.segments
    have en : HighCert.KernelPauseStep w e sig j a d o :=
      ⟨.enter ha sa.segments (HighCert.phase p),.enter p⟩
    have lv : HighCert.KernelPauseStep w e sig (j+1) d c r :=
      ⟨.leave ha sa.segments (HighCert.phase p),.leave p⟩
    have skipA : Kernel.Proofs.Registry.PC.skip a := fun eq => hx (atPc.symm.trans eq)
    have rxA : a.cpu.RIP ≠ KernelLinkMap.pinned.rxCopyEntryPc := fun eq => hr (atPc.symm.trans eq)
    have skipD : Kernel.Proofs.Registry.PC.skip d := by
      intro eq
      rw [p.trip.delivery.rip] at eq
      exact absurd eq (by decide)
    have rxD : d.cpu.RIP ≠ KernelLinkMap.pinned.rxCopyEntryPc := by
      rw [p.trip.delivery.rip]
      decide
    have det := HighCert.kernelDetour p ha sa.segments
    exact ⟨_,c,p.trip.detour (.inr (.inl ⟨en,skipA,rxA,⟨fun _ => ipa.symm ▸ text,ha.masked⟩⟩))
        (.inr (.inl ⟨lv,skipD,rxD,NanoTime.Sys.pauseLeaveControl p⟩)),
      ⟨path.trans det.span,post,p.kernel sa,kept.trans keep,data.trans p.data,mt.trans res,
        hf.trans p.trip.restore.frame⟩,p.consumes⟩

theorem readHeader (handler : KernelHandler w e sig) (hh : h < 13)
    (inv : RA w e z h 0x209e8c b) :
    Resume.PlanCost e sig (PollTick w e sig) 1 k b (fun l c =>
      RA w e z h 0x209e94 c ∧ ∃ t a, Span e sig (DmaRun.AcqCheck e sig) k b t a ∧
        Span e sig (DmaRun.AcqCheck e sig) t a l c ∧
        (view c).regs[1] = memLoad a.cpu.external (bump (Direct.NicAdmin.slot h)) 64) := by
  let p := 0x1601000#64 + bump (h*64) + (0x1000#32).signExtend 64
  have eq : p = bump (Direct.NicAdmin.slot h) := by
    have all : ∀ n : Fin 13, 0x1601000#64 + bump (n.val*64) + (0x1000#32).signExtend 64 =
        bump (Direct.NicAdmin.slot n.val) := by decide +kernel
    exact all ⟨h,hh⟩
  refine (pollProbeAt (ip209e8c p) handler inv.ready inv.state inv.ip ?_
    (fun _ _ => rfl) ⟨_,_,_,_,_,_,rfl,acqWin hh (by decide +kernel)⟩).weaken ?_
  · intro a ha same
    have r7 : (view a).regs[7] = 0x1601000 := by rw [same]; exact inv.di
    have r0 : (view a).regs[0] = bump (h*64) := by rw [same]; exact inv.ax
    exact fetchGuard ha.aperture (worde8c hh) (by direct_regs [r7,r0]; rfl)
  rintro j c ⟨rc,kc,_,_,a,s,m1,m2,t,pre,last⟩
  have ip : c.cpu.RIP = 0x209e94 := by
    change (view c).pc = _
    rw [m2.pc]
    change (view a).pc + bump 8 = _
    rw [m1.pc,show (view b).pc = 0x209e8c from inv.ip]
    decide
  have regs : (view c).regs = Vector.set (view a).regs 1 ((memLoad a.cpu.external p 64).setWidth 64) :=
    m2.regs
  have keep (i : Nat) (hi : i < 32) (ne : 1 ≠ i) :
      (view c).regs[i] = (view b).regs[i] := by
    rw [regs,m1.regs,Vector.getElem_set_ne (by decide : 1 < 32) hi ne]
  have fr : Frame (fun p => Inputs p) (view b).ram (view c).ram :=
    (m1.mem.trans m2.mem).mono fun _ hp => Direct.HighCert.Support.inputs _ hp
  refine ⟨⟨inv.toRep.afterProbe rc kc ip keep fr (by decide) (by decide) (by decide),
    (keep 3 (by decide) (by decide)).trans inv.bx,
    (keep 8 (by decide) (by decide)).trans inv.tag,
    (keep 0 (by decide) (by decide)).trans inv.ax⟩,t,a,pre,last,?_⟩
  rw [regs,Vector.getElem_set_self,BitVec.setWidth_eq,eq]

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X
