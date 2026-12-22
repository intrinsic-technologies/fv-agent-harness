import Kernel.Proofs.UserCopyNetTxClock

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.Leaf.Cq
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen PassiveBytes)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert followOther)
open X86.Helpers
open Kernel.Proofs.Direct.IngressFilter (Low)
open Kernel.Proofs.Direct.NicAdmin.Probe (Budget borrow count count_decreases)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {b c : PlatformState} {x y z : View} {pc pc0 pc1 p : Addr} {op : Form} {Q : View → Prop}

theorem probeSegCopy (site : HighCert.Site (fun _ => True) pc op) (handler : KernelHandler w e sig)
    (ready : HighCert.Ready w e b) (state : KernelState b) (ip : b.cpu.RIP = pc)
    (g : ∀ a : PlatformState, HighCert.Ready w e a → (view a).regs = (view b).regs →
      op.guard (view a))
    (none : ∀ x s, (op.eval x s).write = .none) (operand : CqOperand op)
    (hx : pc ≠ KernelLinkMap.pinned.execCloexecPc := by decide)
    (hr : CopyGuard.Away pc := by unfold CopyGuard.Away; decide)
    (mx : ∀ t, (op.book t).MXCSR = t.MXCSR := by intro t; rfl) :
    Resume.PlanCost e sig (CopyGuard.WithSite e sig 0 (TxTick w e sig)) 1 k b (fun _ c => HighCert.Ready w e c ∧
      KernelState c ∧ Kept b c ∧ DataKept b c ∧ ∃ a s,
        Direct.HighCert.Matches (fun _ => False) (view b) (view a) ∧
        Direct.HighCert.Matches (fun _ => False) ((op.eval (view a) s).apply (view a)) (view c)) := by
  have text : inText b.cpu.RIP := ip ▸ site.bytes.1
  refine Live.single (G := Resume.Eligible sig)
    (I := fun j a => Span e sig (HighCert.KernelPauseStep w e sig) k b j a ∧ HighCert.Ready w e a ∧
        KernelState a ∧ Kept b a ∧ DataKept b a ∧
        Direct.HighCert.Matches (fun _ => False) (view b) (view a) ∧
        Frame (Resume.StableByte w) b.cpu.external a.cpu.external)
    ⟨.zero _ _,ready,state,.refl _,.refl _,.refl _,.refl _⟩ ?_ ?_
  · rintro j a _ _ ⟨_,ha,sa,kept,data,mt,_⟩ blocked
    have raised := ha.raise (sig j)
    have clear : ¬ Resume.Pending (raiseSignal (sig j) a) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have ipa : a.cpu.RIP = pc := mt.pc.trans ip
    obtain ⟨c,o,t⟩ := sample site ha clear ipa (g a ha mt.regs) (fun s => none _ s)
    obtain ⟨rc,kc,dc,cs,ss,carry⟩ := t.after
    have kst : KernelState c := ⟨by rw [cs]; exact sa.cs,by rw [ss]; exact sa.ss,dc.segments sa.data⟩
    have away : CopyGuard.Away a.cpu.RIP := ipa.symm ▸ hr
    exact ⟨c,o,t.edge,⟨.inr (.inr ⟨pc,op,t,hx,hr.1,mx,sa.segments,operand⟩),away.2.1,away.site⟩,
      ⟨rc,kst,kept.trans kc,data.trans dc,a,_,mt,t.result⟩,carry⟩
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
    have rxA : CopyGuard.Away a.cpu.RIP := atPc.symm ▸ hr
    have skipD : Kernel.Proofs.Registry.PC.skip d := by
      intro eq
      rw [p.trip.delivery.rip] at eq
      exact absurd eq (by decide)
    have rxD : CopyGuard.Away d.cpu.RIP := by
      unfold CopyGuard.Away
      rw [p.trip.delivery.rip]
      decide
    have det := HighCert.kernelDetour p ha sa.segments
    exact ⟨_,c,p.trip.detour
      ⟨.inr (.inl ⟨en,skipA,rxA.1,⟨fun _ => ipa.symm ▸ text,ha.masked⟩⟩),rxA.2.1,rxA.site⟩
      ⟨.inr (.inl ⟨lv,skipD,rxD.1,NanoTime.Sys.pauseLeaveControl p⟩),rxD.2.1,rxD.site⟩,
      ⟨path.trans det.span,post,p.kernel sa,kept.trans keep,data.trans p.data,mt.trans res,
        hf.trans p.trip.restore.frame⟩,p.consumes⟩

theorem probeStepCopy (handler : KernelHandler w e sig) (inv : At w e z pc0 b)
    (site : HighCert.Site (fun _ => True) pc0 op)
    (g : ∀ a : PlatformState, HighCert.Ready w e a → (view a).regs = (view b).regs →
      op.guard (view a))
    (none : ∀ y s, (op.eval y s).write = .none)
    (regsEq : ∀ y s, ((op.eval y s).apply y).regs = y.regs)
    (pcEq : ∀ y s, y.pc = pc0 → ((op.eval y s).apply y).pc = pc1) (operand : CqOperand op)
    (hx : pc0 ≠ KernelLinkMap.pinned.execCloexecPc := by decide)
    (hr : CopyGuard.Away pc0 := by unfold CopyGuard.Away; decide)
    (mx : ∀ t, (op.book t).MXCSR = t.MXCSR := by intro t; rfl) :
    Resume.PlanCost e sig (CopyGuard.WithSite e sig 0 (TxTick w e sig)) 1 k b (fun _ c => At w e z pc1 c) := by
  refine (probeSegCopy site handler inv.ready inv.state inv.ip g none operand hx hr mx).weaken ?_
  rintro l c ⟨rc,kc,_,_,a,s,m1,m2⟩
  have ramEq : ((op.eval (view a) s).apply (view a)).ram = (view a).ram := by
    simp [Effect.apply,none]
    rfl
  have regs : (view c).regs = (view b).regs := by rw [m2.regs,regsEq,m1.regs]
  refine At.ofMatch inv rc kc (y := view c) ?_ (.refl _) (by rw [regs]) (by rw [regs])
    (by rw [regs]) (by rw [regs]) (by rw [regs]) ?_
  · rw [m2.pc]
    exact pcEq _ _ (m1.pc.trans inv.ip)
  · intro q hq
    rw [m2.mem q (Direct.HighCert.Support.inputs _ hq.1),ramEq]
    exact m1.mem q (Direct.HighCert.Support.inputs _ hq.1)

theorem hitFrontCopy (handler : KernelHandler w e sig) (inv : At w e z 0x209644 b) :
    ∃ n, Resume.PlanCost e sig (CopyGuard.WithSite e sig 0 (TxTick w e sig)) n k b (fun _ c =>
      Failed w e z c ∨ At w e z 0x209680 c) := by
  have word := (view b).ea (.sib 15 (some 12) 3 .none) 6
  have p1 := probeStepCopy (k := k) (pc1 := 0x20964a) handler inv (ip209644 ((view b).ea (.sib 15 (some 12) 3 .none) 6))
    (fun a ha same => cmpGuard ha.aperture
      (entry_dma 0 2 (by decide) (by decide) inv.r15 inv.r12 rfl)
      (by unfold View.ea View.reg; rw [same]))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun y _ ip => by change y.pc + bump 6 = _; rw [ip]; decide)
    ⟨_,_,_,_,_,_,cqEntry 0 2 (by decide) (by decide) inv.r15 inv.r12 rfl,.inr rfl⟩
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindVariable p1 (S := fun _ c =>
      Failed w e z c ∨ At w e z 0x209680 c) (by
    rintro l c1 at1
    obtain ⟨m2,t2⟩ := RunGuardCold.Cost.bindVariable
      (Kernel.Proofs.CopyNetTx.Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.Leaf.Cq.branch (k := l) handler at1 _ (Kernel.Proofs.CopyNetTx.Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.Leaf.statusWordA at1.ip)) (S := fun _ c =>
        Failed w e z c ∨ At w e z 0x209680 c) (by
      rintro l2 c2 (fail | at2)
      · exact ⟨2,Resume.PlanCost.weaken (Kernel.Proofs.CopyNetTx.Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.Leaf.Cq.failAt handler fail) fun f => Or.inl f⟩
      have p2 := probeStepCopy (k := l2) (pc1 := 0x209652) handler at2
        (ip20964c ((view c2).ea (.sib 15 (some 12) 3 (.d8 2)) 6))
        (fun a ha same => cmpGuard ha.aperture
          (entry_dma 2 1 (by decide) (by decide) at2.r15 at2.r12 rfl)
          (by unfold View.ea View.reg; rw [same]))
        (fun _ _ => rfl) (fun _ _ => rfl) (fun y _ ip => by change y.pc + bump 6 = _; rw [ip]; decide)
        ⟨_,_,_,_,_,_,cqEntry 2 1 (by decide) (by decide) at2.r15 at2.r12 rfl,.inr rfl⟩
      obtain ⟨m3,t3⟩ := RunGuardCold.Cost.bindVariable p2 (S := fun _ c =>
          Failed w e z c ∨ At w e z 0x209680 c) (by
        rintro l3 c3 at3
        obtain ⟨m4,t4⟩ := RunGuardCold.Cost.bindVariable
          (Kernel.Proofs.CopyNetTx.Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.Leaf.Cq.branch (k := l3) handler at3 _ (Kernel.Proofs.CopyNetTx.Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.Leaf.statusByteA at3.ip)) (S := fun _ c =>
            Failed w e z c ∨ At w e z 0x209680 c) (by
          rintro l4 c4 (fail | at4)
          · exact ⟨2,Resume.PlanCost.weaken (Kernel.Proofs.CopyNetTx.Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.Leaf.Cq.failAt handler fail) fun f => Or.inl f⟩
          have p3 := probeStepCopy (k := l4) (pc1 := 0x20965b) handler at4
            (ip209654 ((view c4).ea (.sib 15 (some 12) 3 (.d8 4)) 7))
            (fun a ha same => cmpGuard ha.aperture
              (entry_dma 4 2 (by decide) (by decide) at4.r15 at4.r12 rfl)
              (by unfold View.ea View.reg; rw [same]))
            (fun _ _ => rfl) (fun _ _ => rfl)
            (fun y _ ip => by change y.pc + bump 7 = _; rw [ip]; decide)
            ⟨_,_,_,_,_,_,cqEntry 4 2 (by decide) (by decide) at4.r15 at4.r12 rfl,.inr rfl⟩
          obtain ⟨m5,t5⟩ := RunGuardCold.Cost.bindVariable p3 (S := fun _ c =>
              Failed w e z c ∨ At w e z 0x209680 c) (by
            rintro l5 c5 at5
            obtain ⟨m6,t6⟩ := RunGuardCold.Cost.bindVariable
              (Kernel.Proofs.CopyNetTx.Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.Leaf.Cq.branch (k := l5) handler at5 _ (Kernel.Proofs.CopyNetTx.Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.Leaf.statusLastA at5.ip)) (S := fun _ c =>
                Failed w e z c ∨ At w e z 0x209680 c) (by
              rintro l6 c6 (done | fail)
              · exact ⟨0,.here (Or.inr done)⟩
              · exact ⟨2,Resume.PlanCost.weaken (Kernel.Proofs.CopyNetTx.Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.Leaf.Cq.failAt handler fail) fun f => Or.inl f⟩)
            exact ⟨_,t6⟩)
          exact ⟨_,t5⟩)
        exact ⟨_,t4⟩)
      exact ⟨_,t3⟩)
    exact ⟨_,t2⟩)
  exact ⟨_,total⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.Leaf.Cq
