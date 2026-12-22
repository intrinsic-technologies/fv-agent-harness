import Kernel.Proofs.SysCallAdminPostBell
import Kernel.Proofs.HighCopyIngressNetRxAnswerTick
import Kernel.Proofs.SysCallAdminPollMiss
import Kernel.Proofs.SysCallAdminRead64

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert markOther followOther)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Direct.NicAdmin.Submit (OwnerTest DeadlineCheck deadline)
open Kernel.Proofs.Direct.NanoTime (CallPost mhz)
open Kernel.Proofs.Direct.NicAdmin.Probe (count)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

section Tick
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {b c : PlatformState} {pc : Addr} {op : Form} {Q : View → Prop} {h : Nat}

def AdminOperand (op : Form) : Prop :=
  ∃ (p : Addr) (code : List UInt8) (len bits : Nat) (dst : BitVec 5) (am : AddrMode),
    op = IngressFilter.fetch p code len bits dst am ∧ Inside (Window 0x1602000 2048) p (bits/8)

def PollTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => Kernel.Proofs.Direct.NetRun.DenialVisit.Leaf PollP w e sig k a c o ∨
    (HighCert.KernelPauseStep w e sig k a c o ∧ Kernel.Proofs.Registry.PC.skip a ∧
      a.cpu.RIP ≠ KernelLinkMap.pinned.rxCopyEntryPc ∧ RunControl a) ∨
    ∃ pc op, Sampled w e sig pc op k a c o ∧ pc ≠ KernelLinkMap.pinned.execCloexecPc ∧
      pc ≠ KernelLinkMap.pinned.rxCopyEntryPc ∧ (∀ t, (op.book t).MXCSR = t.MXCSR) ∧
      Segments a ∧ AdminOperand op

omit [Kernel.Proofs.NetworkConfig] in
theorem filePoll {q : Addr} (hp : Registry.fileBytes q) : Widen PollP q := by
  have := Registry.file_bounds hp
  exact .inl (.inr ⟨Registry.PC.Journal.kept_input (.inr hp),fun w => by
    unfold PollArea Window at w; omega⟩)

theorem PollTick.answer (hw : valid w) {a : PlatformState} {o : StepObs}
    (edge : Edge e sig k a c o) (s : PollTick w e sig k a c o) :
    Kernel.Proofs.Direct.SlotModel.NetRow.RxAnswerTick sig k a c o := by
  rcases s with s | ⟨p,skip,_,_⟩ | ⟨pc,op,s,hx,_,mx,_⟩
  · have t := s.1.1
    exact ⟨⟨.inl (t.frame.mono fun _ hp => Widen.roles _ hp),s.1.2,t.frame.mono fun _ hp => filePoll hp⟩,
      .kernel t.kernel,t.mxcsr,fun _ => .kernel t.kernel⟩
  · exact (Kernel.Proofs.Direct.SlotModel.NetRow.RxTrack.pause hw edge p skip).answer
  · exact (Kernel.Proofs.Direct.SlotModel.NetRow.RxTrack.sample s hx mx).answer

omit [Kernel.Proofs.NetworkConfig] in
theorem ownerWin (hh : h < 13) :
    Inside (Window 0x1602000 2048) (bump (Kernel.Proofs.Direct.NicAdmin.slot h) + 3) 1 := by
  have key : ∀ n : Fin 13,
      0x1602000 ≤ (bump (Kernel.Proofs.Direct.NicAdmin.slot n.val) + 3 : Addr).toNat ∧
      (bump (Kernel.Proofs.Direct.NicAdmin.slot n.val) + 3 : Addr).toNat + 1 ≤ 0x1602000 + 2048 := by
    decide +kernel
  obtain ⟨lo,hi⟩ : 0x1602000 ≤ (bump (Kernel.Proofs.Direct.NicAdmin.slot h) + 3 : Addr).toNat ∧
      (bump (Kernel.Proofs.Direct.NicAdmin.slot h) + 3 : Addr).toNat + 1 ≤ 0x1602000 + 2048 := key ⟨h,hh⟩
  refine ⟨by omega,by omega,fun q l u => ?_⟩
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem acqWin {d : BitVec 32} (hh : h < 13)
    (key : ∀ n : Fin 13, 0x1602000 ≤ (0x1601000#64 + bump (n.val*64) + d.signExtend 64).toNat ∧
      (0x1601000#64 + bump (n.val*64) + d.signExtend 64).toNat + 8 ≤ 0x1602000 + 2048) :
    Inside (Window 0x1602000 2048) (0x1601000#64 + bump (h*64) + d.signExtend 64) 8 := by
  obtain ⟨lo,hi⟩ : 0x1602000 ≤ (0x1601000#64 + bump (h*64) + d.signExtend 64).toNat ∧
      (0x1601000#64 + bump (h*64) + d.signExtend 64).toNat + 8 ≤ 0x1602000 + 2048 := key ⟨h,hh⟩
  refine ⟨by omega,by omega,fun q l u => ?_⟩
  unfold Window
  omega

theorem pseg (handler : KernelHandler w e sig) (ready : HighCert.Ready w e b)
    (state : KernelState b) (proof : OtherCert (Widen PollP) n (view b) Q) :
    Resume.PlanCost e sig (PollTick w e sig) n k b (fun _ c => HighCert.Ready w e c ∧
      KernelState c ∧ Kept b c ∧ DataKept b c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  refine ((followOther (i := k) (sig := sig) (fun _ hp => PollP.input hp)
    handler ready.toReady state proof (.refl _)).history.map (Q := PollTick w e sig)
    (fun _ _ _ _ _ s => .inl s)).weaken ?_
  rintro j c ⟨path,_,rd,kc,kp,dk,_,y,hy,mt⟩
  exact ⟨TxComplete.readyAfter ready rd kp (path.map fun _ _ _ _ _ s => s.1.1.kernel),kc,kp,dk,
    y,hy,mt⟩

theorem pprobeSeg (site : HighCert.Site (fun _ => True) pc op) (handler : KernelHandler w e sig)
    (ready : HighCert.Ready w e b) (state : KernelState b) (ip : b.cpu.RIP = pc)
    (g : ∀ a : PlatformState, HighCert.Ready w e a → (view a).regs = (view b).regs →
      op.guard (view a))
    (none : ∀ x s, (op.eval x s).write = .none) (operand : AdminOperand op)
    (hx : pc ≠ KernelLinkMap.pinned.execCloexecPc := by decide)
    (hr : pc ≠ KernelLinkMap.pinned.rxCopyEntryPc := by decide)
    (mx : ∀ t, (op.book t).MXCSR = t.MXCSR := by intro t; rfl) :
    Resume.PlanCost e sig (PollTick w e sig) 1 k b (fun _ c => HighCert.Ready w e c ∧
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

end Tick

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b : PlatformState} {z : View} {h : Nat}

theorem frontA (handler : KernelHandler w e sig) (hh : h < 13) (inv : PAt w e z h 0x209e50 b) :
    Resume.PlanCost e sig (PollTick w e sig) 4 k b (fun _ c =>
      (PAt w e z h 0x209e7d c ∨ PAt w e z h 0x209e5c c) ∧
        (view c).regs[14] = (view b).regs[14]) := by
  have site := ip209e50 (bump (Kernel.Proofs.Direct.NicAdmin.slot h) + 3)
  refine (pprobeSeg site handler inv.ready inv.state inv.ip ?_ (fun _ _ => rfl)
    ⟨_,_,_,_,_,_,rfl,ownerWin hh⟩).bind (m := 3) ?_
  · intro a ha same
    exact fetchGuard ha.aperture (ownerInside hh) (ownerEa (by rw [same]; exact inv.r12))
  rintro j c1 ⟨rc1,kc1,_,_,a,s,m1,m2⟩
  have keep (r : Nat) (hr : r < 32) (n0 : r ≠ 0) : (view c1).regs[r] = (view b).regs[r] := by
    rw [m2.regs]
    change ((view a).put (Form.operandReg 0x41 0) _)[r] = _
    simp only [View.put,Form.operandReg,m1.regs,Vector.getElem_set]
    have idx : ((gprIndex (gprNumber 0 (rexR (UInt8.toBitVec 65)) 0) : Fin 32) : Nat) = 0 := by
      decide
    simp only [idx,Ne.symm n0,ite_false]
  have pc1 : c1.cpu.RIP = 0x209e55 := by
    change (view c1).pc = _
    rw [m2.pc]
    change (view a).pc + bump 5 = _
    have hb : (view b).pc = 0x209e50 := inv.ip
    rw [m1.pc,hb]
    decide
  have mem1 : Frame (fun p => Inputs p) (view b).ram (view c1).ram :=
    (m1.mem.trans m2.mem).mono fun _ hp => Direct.HighCert.Support.inputs _ hp
  have inv1 : PAt w e z h 0x209e55 c1 :=
    ⟨rc1,kc1,pc1,(keep 4 (by decide) (by decide)).trans inv.sp,
      (keep 5 (by decide) (by decide)).trans inv.bp,(keep 3 (by decide) (by decide)).trans inv.bx,
      (keep 12 (by decide) (by decide)).trans inv.r12,(keep 13 (by decide) (by decide)).trans inv.r13,
      (keep 15 (by decide) (by decide)).trans inv.r15,
      inv.frame.trans (mem1.mono fun _ hp => hp.1)⟩
  refine (pseg handler rc1 kc1 (testOwnerA (inv1.ip) inv1.bx)).weaken ?_
  rintro l c ⟨rc,kc,_,_,y,test,my⟩
  have regs (r : Nat) (hr : r < 32) (n0 : r ≠ 0) : y.regs[r] = (view c1).regs[r] :=
    test.keep r hr (by simp [n0])
  have mk (pc : Addr) (ip : y.pc = pc) : PAt w e z h pc c :=
    PAt.ofMatch inv1 rc kc ip my (regs 3 (by decide) (by decide)) (regs 4 (by decide) (by decide))
      (regs 5 (by decide) (by decide)) (regs 12 (by decide) (by decide))
      (regs 13 (by decide) (by decide)) (regs 15 (by decide) (by decide))
      (by rw [test.ram]; exact Frame.refl _)
  have r14 : (view c).regs[14] = (view b).regs[14] := by
    rw [my.regs,regs 14 (by decide) (by decide),keep 14 (by decide) (by decide)]
  rcases test.path with ⟨hit,_⟩ | miss
  · exact ⟨.inl (mk _ hit),r14⟩
  · exact ⟨.inr (mk _ miss),r14⟩

end

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b c : PlatformState} {pc pc0 : Addr} {K : Addr → Prop} {x y z : View} {h : Nat}

theorem missPlanP (handler : KernelHandler w e sig) (nz : mhz z.ram ≠ 0)
    (inv : PAt w e z h 0x209e5c b) :
    ∃ n, Resume.PlanCost e sig (PollTick w e sig) n k b (fun _ c => PAt w e z h 0x209f16 c ∨
      (PAt w e z h 0x209e50 c ∧ count (view c).regs[14] < count (view b).regs[14])) := by
  have plan1 := pseg (k := k) handler inv.ready inv.state
    (missTickPA (fun _ hp => PollP.area hp) inv.ip inv.sp (inv.rate nz))
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindVariable plan1 (S := fun _ c => PAt w e z h 0x209f16 c ∨
      (PAt w e z h 0x209e50 c ∧ count (view c).regs[14] < count (view b).regs[14])) (by
    rintro l c2 ⟨rc2,kc2,_,_,y2,⟨c',tick,post,dl⟩,my2⟩
    have cpk (j : Nat) (hj : j < 32) (n0 : j ≠ 0) (n1 : j ≠ 1) (n2 : j ≠ 2) (n6 : j ≠ 6) :
        c'.regs[j] = (view b).regs[j] := post.regs j hj (by simp; omega)
    have bk (j : Nat) (hj : j < 32) (n0 : j ≠ 0) (n1 : j ≠ 1) (n14 : j ≠ 14) :
        y2.regs[j] = c'.regs[j] := dl.keep j hj (by simp; omega)
    have r4 : y2.regs[4] = (view b).regs[4] := by
      rw [bk 4 (by decide) (by decide) (by decide) (by decide),post.sp,inv.sp]
      decide
    have fr : Frame (fun p => Inputs p ∧ ¬ Window 0x123fde8 24 p) (view b).ram y2.ram := by
      rw [dl.ram]
      exact post.frame.mono fun _ hp => hp.2
    have kk (j : Nat) (hj : j < 32) (n0 : j ≠ 0) (n1 : j ≠ 1) (n2 : j ≠ 2) (n6 : j ≠ 6)
        (n14 : j ≠ 14) : y2.regs[j] = (view b).regs[j] := by
      rw [bk j hj n0 n1 n14,cpk j hj n0 n1 n2 n6]
    have mk (pc : Addr) (ip : y2.pc = pc) : PAt w e z h pc c2 :=
      PAt.ofMatch inv rc2 kc2 ip my2
        (kk 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) r4
        (kk 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (kk 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (kk 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (kk 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) fr
    have c14 : c'.regs[14] = (view b).regs[14] :=
      cpk 14 (by decide) (by decide) (by decide) (by decide) (by decide)
    have dpc := dl.pc
    unfold deadline at dpc
    split at dpc
    · exact ⟨0,.here (.inl (mk _ dpc))⟩
    have at3 := mk _ dpc
    have plan2 := pseg (k := l) handler at3.ready at3.state (retryPA at3.ip)
    obtain ⟨m2,t2⟩ := RunGuardCold.Cost.bindVariable plan2 (S := fun _ c => PAt w e z h 0x209f16 c ∨
        (PAt w e z h 0x209e50 c ∧ count (view c).regs[14] < count (view b).regs[14])) (by
      rintro l3 c3 ⟨rc3,kc3,_,_,y3,⟨path,yregs,yram⟩,my3⟩
      rcases path with ⟨h3,zero⟩ | ⟨h3,_⟩
      · refine ⟨0,.here (.inr ⟨PAt.same at3 rc3 kc3 h3 my3 yregs yram,?_⟩)⟩
        have r14 : (view c3).regs[14] = y2.regs[14] := by rw [my3.regs,yregs,my2.regs]
        have again : y2.regs[1].setWidth 8 = 0 := by rw [← my2.regs]; exact zero
        rw [r14,← c14]
        exact dl.decreases again
      · have at4 := PAt.same at3 rc3 kc3 h3 my3 yregs yram
        refine ⟨1,(pseg (k := l3) handler at4.ready at4.state (exhaustedA at4.ip)).weaken ?_⟩
        rintro l4 c4 ⟨rc4,kc4,_,_,y4,⟨h4,regs4,ram4⟩,my4⟩
        exact .inl (PAt.same at4 rc4 kc4 h4 my4 regs4 ram4))
    exact ⟨_,t2⟩)
  exact ⟨_,total⟩

end

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b : PlatformState} {z : View} {h : Nat}

theorem pollBelow (handler : KernelHandler w e sig) (hh : h < 13) (nz : mhz z.ram ≠ 0) :
    ∀ (N k : Nat) (b : PlatformState), count (view b).regs[14] < N → PAt w e z h 0x209e50 b →
      ∃ n, Resume.PlanCost e sig (PollTick w e sig) n k b (fun _ c =>
        PAt w e z h 0x209e7d c ∨ PAt w e z h 0x209f16 c)
  | 0, _, _, hl, _ => absurd hl (Nat.not_lt_zero _)
  | N+1, k, b, hl, inv => by
    obtain ⟨m,total⟩ := RunGuardCold.Cost.bindVariable (frontA (k := k) handler hh inv)
      (S := fun _ c => PAt w e z h 0x209e7d c ∨ PAt w e z h 0x209f16 c) (by
      rintro j c ⟨front | front,r14⟩
      · exact ⟨0,.here (.inl front)⟩
      · obtain ⟨n1,miss⟩ := missPlanP (k := j) handler nz front
        obtain ⟨m2,t2⟩ := RunGuardCold.Cost.bindVariable miss
          (S := fun _ c => PAt w e z h 0x209e7d c ∨ PAt w e z h 0x209f16 c) (by
          rintro j2 c2 (f | ⟨at2,lt⟩)
          · exact ⟨0,.here (.inr f)⟩
          · rw [r14] at lt
            exact pollBelow handler hh nz N j2 c2 (by omega) at2)
        exact ⟨_,t2⟩)
    exact ⟨_,total⟩

theorem pollLoop (handler : KernelHandler w e sig) (hh : h < 13) (nz : mhz z.ram ≠ 0)
    (inv : PAt w e z h 0x209e50 b) :
    ∃ n, Resume.PlanCost e sig (PollTick w e sig) n k b (fun _ c =>
      PAt w e z h 0x209e7d c ∨ PAt w e z h 0x209f16 c) :=
  pollBelow handler hh nz _ k b (Nat.lt_succ_self _) inv

end

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b : PlatformState} {K : Addr → Prop} {x : View} {z : View} {h : Nat} {r : Addr}

theorem timeoutPlan (handler : KernelHandler w e sig) (inv : PAt w e z h 0x209f16 b)
    (ret : memLoad (view b).ram 0x123fe48 64 = r) (low : r.toNat < 2^30) :
    Resume.PlanCost e sig (PollTick w e sig) 9 k b (fun _ c => HighCert.Ready w e c ∧
      KernelState c ∧ Kept b c ∧ DataKept b c ∧
      ∃ y, (∃ u, AdminEpi r u y ∧ u.ram = (view b).ram ∧ y.regs[0] = 0) ∧ Matches y (view c)) :=
  pseg handler inv.ready inv.state (timeoutA inv.ip inv.sp ret low)

end

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b c : PlatformState} {z : View} {h : Nat} {pc pc' : Addr}

theorem replyProbe {r : BitVec 3} {d : BitVec 32} (handler : KernelHandler w e sig)
    (inv : Rep w e z pc b) (ax : (view b).regs[0] = bump (h*64))
    (site : ∀ p, HighCert.Site (fun _ => True) pc
      (IngressFilter.AdminRead.read64X p 0x48 r (.sib 7 (some 0) 0 (.d32 d))))
    (bound : Inside FlowCert.Dma (0x1601000#64 + bump (h*64) + d.signExtend 64) 8)
    (next : pc + 8 = pc')
    (win : Inside (Window 0x1602000 2048) (0x1601000#64 + bump (h*64) + d.signExtend 64) 8)
    (hx : pc ≠ KernelLinkMap.pinned.execCloexecPc := by decide)
    (hr : pc ≠ KernelLinkMap.pinned.rxCopyEntryPc := by decide)
    (mx : ∀ p t, ((IngressFilter.AdminRead.read64X p 0x48 r (.sib 7 (some 0) 0 (.d32 d))).book t).MXCSR =
      t.MXCSR := by intro p t; rfl) :
    Resume.PlanCost e sig (PollTick w e sig) 1 k b (fun _ c => HighCert.Ready w e c ∧
      KernelState c ∧ c.cpu.RIP = pc' ∧
      (∀ j (hj : j < 32), (gprIndex (Form.operandReg 0x48 r) : Nat) ≠ j →
        (view c).regs[j] = (view b).regs[j]) ∧
      Frame (fun p => Inputs p) (view b).ram (view c).ram) := by
  refine (pprobeSeg (site (0x1601000#64 + bump (h*64) + d.signExtend 64)) handler inv.ready
    inv.state inv.ip ?_ (fun _ _ => rfl) ⟨_,_,_,_,_,_,rfl,win⟩ hx hr (mx _)).weaken ?_
  · intro a ha same
    have r7 : (view a).regs[7] = 0x1601000 := by rw [same]; exact inv.di
    have r0 : (view a).regs[0] = bump (h*64) := by rw [same]; exact ax
    exact fetchGuard ha.aperture bound (by direct_regs [r7,r0])
  rintro j c ⟨rc,kc,_,_,a,s,m1,m2⟩
  refine ⟨rc,kc,?_,fun i hi ne => ?_,(m1.mem.trans m2.mem).mono fun _ hp =>
    Direct.HighCert.Support.inputs _ hp⟩
  · change (view c).pc = _
    rw [m2.pc]
    change (view a).pc + bump 8 = _
    have hb : (view b).pc = pc := inv.ip
    rw [m1.pc,hb]
    exact next
  · rw [m2.regs]
    change ((view a).put (Form.operandReg 0x48 r) _)[i] = _
    simp only [View.put,m1.regs,Vector.getElem_set,ne,ite_false]

theorem repSeg {n : Nat} {Q : View → Prop} (handler : KernelHandler w e sig)
    (inv : Rep w e z pc b)
    (proof : OtherCert (Kernel.Proofs.Direct.NetRun.DenialVisit.Widen PollP) n (view b) Q) :
    Resume.PlanCost e sig (PollTick w e sig) n k b (fun _ c => HighCert.Ready w e c ∧
      KernelState c ∧ ∃ y, Q y ∧ Matches y (view c)) :=
  (pseg handler inv.ready inv.state proof).weaken fun ⟨rc,kc,_,_,y,hy,my⟩ => ⟨rc,kc,y,hy,my⟩

end

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b c y : PlatformState} {z : View} {h : Nat} {r : Addr}

theorem timeoutReturn (handler : KernelHandler w e sig) (inv : PAt w e z h 0x209f16 b)
    (ret : memLoad (view b).ram 0x123fe48 64 = r) (low : r.toNat < 2^30) :
    Resume.PlanCost e sig (PollTick w e sig) 9 k b (fun _ c => Returned w e r (view b) c ∧
      (view c).regs[0] = 0) := by
  refine (timeoutPlan handler inv ret low).weaken ?_
  rintro l c ⟨rc,kc,_,_,y,⟨u,epi,uram,ax⟩,my⟩
  refine ⟨⟨rc,kc,my.pc.trans epi.pc,by rw [my.regs]; exact epi.sp,
    by rw [my.regs,epi.bx,uram],by rw [my.regs,epi.r12,uram],by rw [my.regs,epi.r13,uram],
    by rw [my.regs,epi.r14,uram],by rw [my.regs,epi.r15,uram],by rw [my.regs,epi.bp,uram],?_⟩,
    by rw [my.regs]; exact ax⟩
  exact fun p hp => (my.mem p hp.1).trans (by rw [epi.ram,uram])

end

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X
