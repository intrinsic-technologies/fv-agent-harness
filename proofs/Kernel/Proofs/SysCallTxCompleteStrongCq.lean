import Kernel.Proofs.SysCallTxCompleteLeaf
import Kernel.Proofs.SysCallTxCompleteLoop
import Kernel.Proofs.SysCallTxCompleteMiss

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

def CqOperand (op : Form) : Prop :=
  ∃ (p : Addr) (code : List UInt8) (n bits : Nat) (am : AddrMode) (v : BitVec bits), Inside (Window 0x1603000 4096) p (bits/8) ∧
    (op = NetRun.probe p code n bits am v ∨ op = TxComplete.cmpProbe p code n bits am v)

def TxTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => Kernel.Proofs.Direct.NetRun.DenialVisit.Leaf TxComplete.TxP w e sig k a c o ∨
    (HighCert.KernelPauseStep w e sig k a c o ∧ Kernel.Proofs.Registry.PC.skip a ∧
      a.cpu.RIP ≠ KernelLinkMap.pinned.rxCopyEntryPc ∧ RunControl a) ∨
    ∃ pc op, Sampled w e sig pc op k a c o ∧ pc ≠ KernelLinkMap.pinned.execCloexecPc ∧
      pc ≠ KernelLinkMap.pinned.rxCopyEntryPc ∧ (∀ t, (op.book t).MXCSR = t.MXCSR) ∧
      Segments a ∧ ∃ (p : Addr) (code : List UInt8) (n bits : Nat) (am : AddrMode) (v : BitVec bits),
        Inside (Window 0x1603000 4096) p (bits/8) ∧
        (op = NetRun.probe p code n bits am v ∨ op = TxComplete.cmpProbe p code n bits am v)

omit [Kernel.Proofs.NetworkConfig] in
theorem cqPhase {hb : BitVec 8} (r15 : x.regs[15] = 0x1603000)
    (r12 : x.regs[12] = hb.setWidth 64) : Inside (Window 0x1603000 4096) (x.ea phaseAm 6) 1 := by
  have e : x.ea phaseAm 6 = x.regs[15] + (x.regs[12] <<< 3) + 3 := rfl
  have v := ea_value hb
  have h := hb.isLt
  rw [e,r15,r12]
  refine ⟨by omega,by omega,fun p lo hi => ?_⟩
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem cqEntry {hb : BitVec 8} {a : Addr} (off n : Nat) (h : off + n ≤ 8) (hn : 0 < n)
    (r15 : x.regs[15] = 0x1603000) (r12 : x.regs[12] = hb.setWidth 64)
    (ea : a = x.regs[15] + (x.regs[12] <<< 3) + BitVec.ofNat 64 off) :
    Inside (Window 0x1603000 4096) a n := by
  have v := ea_off hb off (by omega)
  have hh := hb.isLt
  rw [ea,r15,r12]
  refine ⟨by omega,by omega,fun q lo hi => ?_⟩
  unfold Window
  omega

theorem seg (handler : KernelHandler w e sig) (ready : HighCert.Ready w e b)
    (state : KernelState b) (proof : OtherCert (Widen TxComplete.TxP) n (view b) Q) :
    Resume.PlanCost e sig (TxTick w e sig) n k b (fun _ c => HighCert.Ready w e c ∧
      KernelState c ∧ Kept b c ∧ DataKept b c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  refine ((followOther (i := k) (sig := sig) (fun _ hp => TxP.input hp)
    handler ready.toReady state proof (.refl _)).history.map (Q := TxTick w e sig)
    (fun _ _ _ _ _ s => .inl s)).weaken ?_
  rintro j c ⟨path,_,rd,kc,kp,dk,_,y,hy,mt⟩
  exact ⟨readyAfter ready rd kp (path.map fun _ _ _ _ _ s => s.1.1.kernel),kc,kp,dk,y,hy,mt⟩

theorem probeSeg (site : HighCert.Site (fun _ => True) pc op) (handler : KernelHandler w e sig)
    (ready : HighCert.Ready w e b) (state : KernelState b) (ip : b.cpu.RIP = pc)
    (g : ∀ a : PlatformState, HighCert.Ready w e a → (view a).regs = (view b).regs →
      op.guard (view a))
    (none : ∀ x s, (op.eval x s).write = .none) (operand : CqOperand op)
    (hx : pc ≠ KernelLinkMap.pinned.execCloexecPc := by decide)
    (hr : pc ≠ KernelLinkMap.pinned.rxCopyEntryPc := by decide)
    (mx : ∀ t, (op.book t).MXCSR = t.MXCSR := by intro t; rfl) :
    Resume.PlanCost e sig (TxTick w e sig) 1 k b (fun _ c => HighCert.Ready w e c ∧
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
    exact ⟨c,o,t.edge,.inr (.inr ⟨pc,op,t,hx,hr,mx,sa.segments,operand⟩),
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

theorem failAt (handler : KernelHandler w e sig) (inv : At w e z 0x20965d b) :
    Resume.PlanCost e sig (TxTick w e sig) 2 k b (fun _ c => Failed w e z c) := by
  refine (seg handler inv.ready inv.state (failCutA txp_scratch inv.ip inv.sp)).weaken ?_
  rintro l c ⟨rc,kc,_,_,y,cut,my⟩
  have keep (j : Nat) (hj : j < 32) (n4 : j ≠ 4) (n7 : j ≠ 7) :
      (view c).regs[j] = (view b).regs[j] := by
    rw [my.regs]
    exact cut.keep j hj (by simp; omega)
  have inside : Inside Inputs 0x123fed8 8 :=
    (stack8 (by decide) (by decide)).mono fun _ hp => Workspace.input hp
  have st : Frame (fun p => ¬ Window 0x123fec8 24 p) (view b).ram
      (memStore (view b).ram 0x123fed8 (0x209667 : Addr)) :=
    Frame.afterWrite _ _ _ (.refl _) (by decide)
      fun p hp lo hi => hp ⟨by simp at lo; omega,by simp at hi; omega⟩
  refine ⟨rc,kc,my.pc.trans cut.pc,by rw [my.regs]; exact cut.sp,by rw [my.regs]; exact cut.di,
    (keep 3 (by decide) (by decide) (by decide)).trans inv.bx,?_,?_⟩
  · change memLoad (view c).ram 0x123fed8 64 = _
    rw [my.mem.load (n := 64) inside,cut.ram]
    exact word64_at _ _ _
  · refine inv.frame.trans fun p hp => ?_
    change peek (view c).ram p = peek (view b).ram p
    rw [my.mem p hp.1,cut.ram]
    exact st p hp.2

theorem missPlan (handler : KernelHandler w e sig) (nz : Direct.NanoTime.mhz z.ram ≠ 0)
    (inv : At w e z 0x209627 b) :
    ∃ n, Resume.PlanCost e sig (TxTick w e sig) n k b (fun _ c => Failed w e z c ∨
      (At w e z 0x209610 c ∧ count (view c).regs[13] < count (view b).regs[13])) := by
  have plan1 := seg (k := k) handler inv.ready inv.state
    (missTickA txp_scratch inv.ip inv.sp (mhz_at inv nz))
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindVariable plan1 (S := fun _ c => Failed w e z c ∨
      (At w e z 0x209610 c ∧ count (view c).regs[13] < count (view b).regs[13])) (by
    rintro l c2 ⟨rc2,kc2,_,_,y2,⟨c',tick,post,bud⟩,my2⟩
    have cpk (j : Nat) (hj : j < 32) (n0 : j ≠ 0) (n1 : j ≠ 1) (n2 : j ≠ 2) (n6 : j ≠ 6) :
        c'.regs[j] = (view b).regs[j] := post.regs j hj (by simp; omega)
    have bk (j : Nat) (hj : j < 32) (n0 : j ≠ 0) (n1 : j ≠ 1) (n2 : j ≠ 2) (n13 : j ≠ 13) :
        y2.regs[j] = c'.regs[j] := bud.regs j hj (by simp; omega)
    have r4 : y2.regs[4] = (view b).regs[4] := by
      rw [bk 4 (by decide) (by decide) (by decide) (by decide) (by decide),post.sp,inv.sp]
      decide
    have fr : Frame (fun p => Inputs p ∧ ¬ Window 0x123fec8 24 p) (view b).ram y2.ram := by
      rw [bud.ram]
      exact post.frame.mono fun _ hp => hp.2
    have mk (pc : Addr) (ip : y2.pc = pc) : At w e z pc c2 :=
      At.ofMatch inv rc2 kc2 ip my2
        (by rw [bk 3 (by decide) (by decide) (by decide) (by decide) (by decide),
          cpk 3 (by decide) (by decide) (by decide) (by decide) (by decide)]) r4
        (by rw [bk 5 (by decide) (by decide) (by decide) (by decide) (by decide),
          cpk 5 (by decide) (by decide) (by decide) (by decide) (by decide)])
        (by rw [bk 12 (by decide) (by decide) (by decide) (by decide) (by decide),
          cpk 12 (by decide) (by decide) (by decide) (by decide) (by decide)])
        (by rw [bk 15 (by decide) (by decide) (by decide) (by decide) (by decide),
          cpk 15 (by decide) (by decide) (by decide) (by decide) (by decide)]) fr
    have left : y2.regs[13] = (c'.regs[13].setWidth 32 - 1#32).setWidth 64 := bud.left
    have byte : y2.regs[1].setWidth 8 = borrow c'.regs[13] := bud.byte
    have c13 : c'.regs[13] = (view b).regs[13] :=
      cpk 13 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases bud.path with h | h
    · exact ⟨2,(failAt handler (mk _ h)).weaken fun f => Or.inl f⟩
    have at3 := mk _ h
    have plan2 := seg (k := l) handler at3.ready at3.state (retryA at3.ip)
    obtain ⟨m2,t2⟩ := RunGuardCold.Cost.bindVariable plan2 (S := fun _ c => Failed w e z c ∨
        (At w e z 0x209610 c ∧ count (view c).regs[13] < count (view b).regs[13])) (by
      rintro l3 c3 ⟨rc3,kc3,_,_,y3,⟨path,yregs,yram⟩,my3⟩
      rcases path with ⟨h3,zero⟩ | ⟨h3,_⟩
      · refine ⟨0,.here (.inr ⟨At.same at3 rc3 kc3 h3 my3 yregs yram,?_⟩)⟩
        have r13 : (view c3).regs[13] = y2.regs[13] := by rw [my3.regs,yregs,my2.regs]
        have b0 : borrow c'.regs[13] = 0 := by rw [← byte,← my2.regs]; exact zero
        rw [r13,left,← c13]
        exact count_decreases _ b0
      · have at4 := At.same at3 rc3 kc3 h3 my3 yregs yram
        refine ⟨1+2,(seg (k := l3) handler at4.ready at4.state (jmpOutA at4.ip)).bind ?_⟩
        rintro l4 c4 ⟨rc4,kc4,_,_,y4,⟨h4,regs4,ram4⟩,my4⟩
        exact (failAt handler (At.same at4 rc4 kc4 h4 my4 regs4 ram4)).weaken fun f => Or.inl f)
    exact ⟨_,t2⟩)
  exact ⟨_,total⟩

theorem probeStep (handler : KernelHandler w e sig) (inv : At w e z pc0 b)
    (site : HighCert.Site (fun _ => True) pc0 op)
    (g : ∀ a : PlatformState, HighCert.Ready w e a → (view a).regs = (view b).regs →
      op.guard (view a))
    (none : ∀ y s, (op.eval y s).write = .none)
    (regsEq : ∀ y s, ((op.eval y s).apply y).regs = y.regs)
    (pcEq : ∀ y s, y.pc = pc0 → ((op.eval y s).apply y).pc = pc1) (operand : CqOperand op)
    (hx : pc0 ≠ KernelLinkMap.pinned.execCloexecPc := by decide)
    (hr : pc0 ≠ KernelLinkMap.pinned.rxCopyEntryPc := by decide)
    (mx : ∀ t, (op.book t).MXCSR = t.MXCSR := by intro t; rfl) :
    Resume.PlanCost e sig (TxTick w e sig) 1 k b (fun _ c => At w e z pc1 c) := by
  refine (probeSeg site handler inv.ready inv.state inv.ip g none operand hx hr mx).weaken ?_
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

theorem branch (handler : KernelHandler w e sig) (inv : At w e z pc0 b) {n : Nat}
    {A B : Addr} (cond : Bool)
    (cert : OtherCert (Widen TxComplete.TxP) n (view b) (fun y =>
      y.pc = (if cond then A else B) ∧ y.regs = (view b).regs ∧ y.ram = (view b).ram)) :
    Resume.PlanCost e sig (TxTick w e sig) n k b (fun _ c => At w e z A c ∨ At w e z B c) := by
  refine (seg handler inv.ready inv.state cert).weaken ?_
  rintro l c ⟨rc,kc,_,_,y,⟨ypc,yregs,yram⟩,my⟩
  cases cond
  · exact .inr (At.same inv rc kc (by rw [ypc]; rfl) my yregs yram)
  · exact .inl (At.same inv rc kc (by rw [ypc]; rfl) my yregs yram)

theorem hitFront (handler : KernelHandler w e sig) (inv : At w e z 0x209644 b) :
    ∃ n, Resume.PlanCost e sig (TxTick w e sig) n k b (fun _ c =>
      Failed w e z c ∨ At w e z 0x209680 c) := by
  have word := (view b).ea (.sib 15 (some 12) 3 .none) 6
  have p1 := probeStep (k := k) (pc1 := 0x20964a) handler inv (ip209644 ((view b).ea (.sib 15 (some 12) 3 .none) 6))
    (fun a ha same => cmpGuard ha.aperture
      (entry_dma 0 2 (by decide) (by decide) inv.r15 inv.r12 rfl)
      (by unfold View.ea View.reg; rw [same]))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun y _ ip => by change y.pc + bump 6 = _; rw [ip]; decide)
    ⟨_,_,_,_,_,_,cqEntry 0 2 (by decide) (by decide) inv.r15 inv.r12 rfl,.inr rfl⟩
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindVariable p1 (S := fun _ c =>
      Failed w e z c ∨ At w e z 0x209680 c) (by
    rintro l c1 at1
    obtain ⟨m2,t2⟩ := RunGuardCold.Cost.bindVariable
      (branch (k := l) handler at1 _ (statusWordA at1.ip)) (S := fun _ c =>
        Failed w e z c ∨ At w e z 0x209680 c) (by
      rintro l2 c2 (fail | at2)
      · exact ⟨2,(failAt handler fail).weaken fun f => Or.inl f⟩
      have p2 := probeStep (k := l2) (pc1 := 0x209652) handler at2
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
          (branch (k := l3) handler at3 _ (statusByteA at3.ip)) (S := fun _ c =>
            Failed w e z c ∨ At w e z 0x209680 c) (by
          rintro l4 c4 (fail | at4)
          · exact ⟨2,(failAt handler fail).weaken fun f => Or.inl f⟩
          have p3 := probeStep (k := l4) (pc1 := 0x20965b) handler at4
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
              (branch (k := l5) handler at5 _ (statusLastA at5.ip)) (S := fun _ c =>
                Failed w e z c ∨ At w e z 0x209680 c) (by
              rintro l6 c6 (done | fail)
              · exact ⟨0,.here (Or.inr done)⟩
              · exact ⟨2,(failAt handler fail).weaken fun f => Or.inl f⟩)
            exact ⟨_,t6⟩)
          exact ⟨_,t5⟩)
        exact ⟨_,t4⟩)
      exact ⟨_,t3⟩)
    exact ⟨_,t2⟩)
  exact ⟨_,total⟩

theorem successPlan (handler : KernelHandler w e sig) (zret : memLoad z.ram 0x123ff18 64 = 0x200cae)
    (inv : At w e z 0x209680 b) :
    Resume.PlanCost e sig (TxTick w e sig) 11 k b (fun _ c => Done w e z c) := by
  let v := (incSpec (StatusFlags.ofRFLAGS (view b).flags) (memLoad (view b).ram 0x62a9e4#64 16)).1
  have slot (a : Addr) (lo : 0x123fee0 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x1240000) :
      memLoad (memStore (view b).ram 0x62a9e4#64 v) a 64 = memLoad (saved z) a 64 := by
    rw [read_past _ _ _ _ _ (by unfold Separate; simp only [BitVec.reduceToNat]; omega)]
    exact inv.frame.load ⟨by omega,by omega,fun p l h => ⟨Workspace.input (.inr (.inl ⟨by omega,by omega⟩)),
      fun w => by unfold Window at w; omega⟩⟩
  have head0 : memLoad (view b).ram 0x62a9e4#64 16 = memLoad z.ram 0x62a9e4#64 16 := by
    have h1 : memLoad (view b).ram 0x62a9e4#64 16 = memLoad (saved z) 0x62a9e4#64 16 :=
      inv.frame.load ⟨by decide,by decide,fun p l h => ⟨Workspace.input (.inl ⟨by simp at l; omega,
        by simp at h; omega⟩),fun w => by unfold Window at w; simp at l h; omega⟩⟩
    rw [h1]
    exact (saved_frame z).load ⟨by decide,by decide,fun p l h w => by
      unfold Window at w; simp at l h; omega⟩
  have cert : OtherCert (Widen TxComplete.TxP) 11 (view b) (fun y => ∃ y2,
      Epi y2 y ∧ y2.regs = (view b).regs ∧ y2.ram = memStore (view b).ram 0x62a9e4#64 v) := by
    refine (incHeadA (fun _ h => TxP.head h) inv.ip).bind (k := 10) fun y1 h1 => ?_
    obtain ⟨p1,r1,m1⟩ := h1
    refine (joinEpilogueA p1).bind (k := 9) fun y2 h2 => ?_
    obtain ⟨p2,r2,m2⟩ := h2
    have sp2 : y2.regs[4] = 0x123fee0 := by rw [r2,r1]; exact inv.sp
    have ret2 : memLoad y2.ram 0x123ff18 64 = 0x200cae := by
      rw [m2,m1,slot 0x123ff18 (by decide) (by decide)]
      rw [(saved_frame z).load ⟨by decide,by decide,fun p l h w => by
        unfold Window at w; simp at l h; omega⟩]
      exact zret
    exact (epilogueA p2 sp2 ret2).weaken fun y h => ⟨y2,h,by rw [r2,r1],by rw [m2,m1]⟩
  refine (seg handler inv.ready inv.state cert).weaken ?_
  rintro l c ⟨rc,kc,_,_,y,⟨y2,epi,r2,m2⟩,my⟩
  have ld (a : Addr) (lo : 0x123fee0 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x1240000) :
      memLoad y2.ram a 64 = memLoad (saved z) a 64 := by
    rw [m2]; exact slot a lo hi
  refine ⟨rc,kc,my.pc.trans epi.pc,by rw [my.regs]; exact epi.sp,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [my.regs,epi.ax,r2]; exact inv.bx
  · rw [my.regs,epi.bx]; exact ld _ (by decide) (by decide)
  · rw [my.regs,epi.r12]; exact ld _ (by decide) (by decide)
  · rw [my.regs,epi.r13]; exact ld _ (by decide) (by decide)
  · rw [my.regs,epi.r14]; exact ld _ (by decide) (by decide)
  · rw [my.regs,epi.r15]; exact ld _ (by decide) (by decide)
  · rw [my.regs,epi.bp]; exact ld _ (by decide) (by decide)
  · have inside : Inside Inputs 0x62a9e4#64 2 :=
      ⟨by decide,by decide,fun p l h => Workspace.input (.inl ⟨by simp at l; omega,by simp at h; omega⟩)⟩
    change memLoad (view c).ram 0x62a9e4#64 16 = _
    rw [my.mem.load (n := 16) inside,epi.ram,m2,read_back _ _ _ (by decide) (by decide),← head0]
    rfl

end Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.Leaf.Cq
