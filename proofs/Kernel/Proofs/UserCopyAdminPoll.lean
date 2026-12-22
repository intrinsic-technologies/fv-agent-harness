import Kernel.Proofs.DmaRunDestroyPoll
import Kernel.Proofs.UserCopyOtherOpcode
import Kernel.Proofs.UserCopyPlainReplay

variable [Kernel.Proofs.NetworkConfig]

copy_other_replay Kernel.Proofs.CopyAdmin [] in Kernel.Proofs.Direct.SlotModel.NetRun.Admin.testOwnerA

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Copy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Direct.CopyGuard (OtherCert followOther Away awayOfFirst)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

abbrev CheckedPoll (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  CopyGuard.WithNoEntry (PollTick w e sig)

section Tick
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {b c : PlatformState} {pc : Addr} {op : Form} {Q : View → Prop} {h : Nat}

theorem checkedSegment (handler : KernelHandler w e sig) (ready : HighCert.Ready w e b)
    (state : KernelState b) (proof : OtherCert (Widen PollP) n (view b) Q) :
    Resume.PlanCost e sig (CheckedPoll w e sig) n k b (fun _ c => HighCert.Ready w e c ∧
      KernelState c ∧ Kept b c ∧ DataKept b c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  refine ((followOther (i := k) (sig := sig) (fun _ hp => PollP.input hp)
    handler ready.toReady state proof (.refl _)).history.map (Q := CheckedPoll w e sig)
    (fun _ _ _ _ _ s => ⟨.inl s.original,s.2.noEntry⟩)).weaken ?_
  rintro j c ⟨path,_,rd,kc,kp,dk,_,y,hy,mt⟩
  exact ⟨TxComplete.readyAfter ready rd kp (path.map fun _ _ _ _ _ s => s.1.1.kernel),kc,kp,dk,
    y,hy,mt⟩

theorem checkedProbe (site : HighCert.Site (fun _ => True) pc op) (handler : KernelHandler w e sig)
    (ready : HighCert.Ready w e b) (state : KernelState b) (ip : b.cpu.RIP = pc)
    (g : ∀ a : PlatformState, HighCert.Ready w e a → (view a).regs = (view b).regs →
      op.guard (view a))
    (none : ∀ x s, (op.eval x s).write = .none) (operand : AdminOperand op)
    (hx : pc ≠ KernelLinkMap.pinned.execCloexecPc := by decide)
    (hr : Away pc := by unfold Away; decide)
    (mx : ∀ t, (op.book t).MXCSR = t.MXCSR := by intro t; rfl) :
    Resume.PlanCost e sig (CheckedPoll w e sig) 1 k b (fun l c => HighCert.Ready w e c ∧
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
      .inr (.inr ⟨pc,op,t,hx,hr.1,mx,sa.segments,operand⟩)
    exact ⟨c,o,t.edge,⟨check,ipa.symm ▸ hr.noEntry⟩,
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
    have rxA : Away a.cpu.RIP := atPc.symm ▸ hr
    have skipD : Kernel.Proofs.Registry.PC.skip d := by
      intro eq
      rw [p.trip.delivery.rip] at eq
      exact absurd eq (by decide)
    have rxD : Away d.cpu.RIP := by
      unfold Away
      rw [p.trip.delivery.rip]
      decide
    have det := HighCert.kernelDetour p ha sa.segments
    exact ⟨_,c,p.trip.detour ⟨.inr (.inl ⟨en,skipA,rxA.1,⟨fun _ => ipa.symm ▸ text,ha.masked⟩⟩),rxA.noEntry⟩
        ⟨.inr (.inl ⟨lv,skipD,rxD.1,NanoTime.Sys.pauseLeaveControl p⟩),rxD.noEntry⟩,
      ⟨path.trans det.span,post,p.kernel sa,kept.trans keep,data.trans p.data,mt.trans res,
        hf.trans p.trip.restore.frame⟩,p.consumes⟩

end Tick

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b : PlatformState} {z : View} {h : Nat}

theorem checkedFront (handler : KernelHandler w e sig) (hh : h < 13) (inv : PAt w e z h 0x209e50 b) :
    Resume.PlanCost e sig (CheckedPoll w e sig) 4 k b (fun _ c =>
      (PAt w e z h 0x209e7d c ∨ PAt w e z h 0x209e5c c) ∧
        (view c).regs[14] = (view b).regs[14]) := by
  have site := ip209e50 (bump (Kernel.Proofs.Direct.NicAdmin.slot h) + 3)
  refine (checkedProbe site handler inv.ready inv.state inv.ip ?_ (fun _ _ => rfl)
    ⟨_,_,_,_,_,_,rfl,ownerWin hh⟩).bind (m := 3) ?_
  · intro a ha same
    exact fetchGuard ha.aperture (ownerInside hh) (ownerEa (by rw [same]; exact inv.r12))
  rintro j c1 ⟨rc1,kc1,_,_,a,s,m1,m2,_⟩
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
  refine (checkedSegment handler rc1 kc1 (Kernel.Proofs.CopyAdmin.Kernel.Proofs.Direct.SlotModel.NetRun.Admin.testOwnerA (inv1.ip) inv1.bx)).weaken ?_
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
  {b c : PlatformState} {z : View} {h : Nat} {pc pc' : Addr}

theorem checkedReplyProbe {r : BitVec 3} {d : BitVec 32} (handler : KernelHandler w e sig)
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
    Resume.PlanCost e sig (CheckedPoll w e sig) 1 k b (fun _ c => HighCert.Ready w e c ∧
      KernelState c ∧ c.cpu.RIP = pc' ∧
      (∀ j (hj : j < 32), (gprIndex (Form.operandReg 0x48 r) : Nat) ≠ j →
        (view c).regs[j] = (view b).regs[j]) ∧
      Frame (fun p => Inputs p) (view b).ram (view c).ram) := by
  have read := site (0x1601000#64 + bump (h*64) + d.signExtend 64)
  have miss : Away pc := awayOfFirst (b := 0x48) read.bytes (by decide)
  refine (checkedProbe read handler inv.ready
    inv.state inv.ip ?_ (fun _ _ => rfl) ⟨_,_,_,_,_,_,rfl,win⟩ hx ⟨hr,miss.2⟩ (mx _)).weaken ?_
  · intro a ha same
    have r7 : (view a).regs[7] = 0x1601000 := by rw [same]; exact inv.di
    have r0 : (view a).regs[0] = bump (h*64) := by rw [same]; exact ax
    exact fetchGuard ha.aperture bound (by direct_regs [r7,r0])
  rintro j c ⟨rc,kc,_,_,a,s,m1,m2,_⟩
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

end

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b : PlatformState} {z : View} {h : Nat}

theorem checkedHeader (handler : KernelHandler w e sig) (hh : h < 13)
    (inv : RA w e z h 0x209e8c b) :
    Resume.PlanCost e sig (CheckedPoll w e sig) 1 k b (fun l c =>
      RA w e z h 0x209e94 c ∧ ∃ t a, Span e sig (DmaRun.AcqCheck e sig) k b t a ∧
        Span e sig (DmaRun.AcqCheck e sig) t a l c ∧
        (view c).regs[1] = memLoad a.cpu.external (bump (Direct.NicAdmin.slot h)) 64) := by
  let p := 0x1601000#64 + bump (h*64) + (0x1000#32).signExtend 64
  have eq : p = bump (Direct.NicAdmin.slot h) := by
    have all : ∀ n : Fin 13, 0x1601000#64 + bump (n.val*64) + (0x1000#32).signExtend 64 =
        bump (Direct.NicAdmin.slot n.val) := by decide +kernel
    exact all ⟨h,hh⟩
  refine (checkedProbe (ip209e8c p) handler inv.ready inv.state inv.ip ?_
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

end

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Copy

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
copy_other_replay Kernel.Proofs.CopyTeardown [] in Kernel.Proofs.Direct.SlotModel.NetRun.Admin.Clock.runA

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin.Clock
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Kernel.Proofs.Direct.CopyGuard (OtherCert markOther)
open Kernel.Proofs.Direct.NanoTime (Caller AtRead ReadPost Converted Post CallPost globals nanos boot
  mhz fraction whole scaledRem boot_input mhz_input)
open Kernel.Proofs.Direct.NicAdmin.Probe (Budget)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {K : Addr → Prop} {ret tick : Addr} {x y z t u : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem checkedInvoke {pc ret : Addr} (hK : ∀ q, K q → ¬ Window 0x123fde8 0x50 q)
    (site : NanoTime.Invocation pc ret) (okpc : (pc == 0x202310) = false)
    (other : (pc == 0x205b90 || pc == 0x208280 || pc == 0x205970 || pc == 0x205db0) = false)
    (ip : x.pc = pc) (sp : x.regs[4] = 0x123fe00) (nz : mhz x.ram ≠ 0) :
    OtherCert K 19 x (fun y => ∃ tick, CallPost 0x123fde8 ret x tick y) := by
  obtain ⟨d,call,target,after,low⟩ := site
  have off : x.sp - 8 = (0x123fde8 : Addr)+16 := by
    change x.regs[4] - 8 = _
    rw [sp]
    decide
  have timed : boot (memStore x.ram ((0x123fde8 : Addr)+16) ret) = boot x.ram := by
    apply read_past
    unfold Separate
    simp only [BitVec.reduceToNat,BitVec.reduceAdd]
    omega
  have rate : mhz (memStore x.ram ((0x123fde8 : Addr)+16) ret) = mhz x.ram := by
    apply read_past
    unfold Separate
    simp only [BitVec.reduceToNat,BitVec.reduceAdd]
    omega
  refine AvoidCert.call (markOther _ _ call okpc unchanged other) 0x206d60 ret target after (by decide) ip ?_ ?_ ?_
  · rw [off]; exact TxComplete.stack8 (by decide) (by decide)
  · rw [off]; exact avoidScratch hK _ (by decide) (by decide) _
  rw [off]
  let callee : View := ⟨0x206d60,x.put 4 ((0x123fde8 : Addr)+16),x.flags,
    memStore x.ram ((0x123fde8 : Addr)+16) ret⟩
  have pre : Caller 0x123fde8 ret callee := by
    refine ⟨rfl,by simp [callee,View.put],⟨by decide,by decide,fun p a b => .inr (.inl ⟨?_,?_⟩)⟩,?_,
      low,word64_at _ _ _,?_⟩
    · simp at a; omega
    · simp at b; omega
    · unfold Separate; simp only [BitVec.reduceToNat]; omega
    · exact rate.symm ▸ nz
  apply (Kernel.Proofs.CopyTeardown.Kernel.Proofs.Direct.SlotModel.NetRun.Admin.Clock.runA hK pre).weaken
  rintro y ⟨tick,h⟩
  have first : boot callee.ram = boot x.ram := timed
  have freq : mhz callee.ram = mhz x.ram := rate
  refine ⟨tick,h.pc,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h.sp]; try decide
  · rw [h.ax,first,freq]
  · rw [h.cx,freq]
  · rw [h.dx,first,freq]
  · rw [h.si,first,freq]
  · intro j hj free
    by_cases eq : j = 4
    · subst j
      rw [h.sp,sp]
      decide
    · rw [h.regs j hj (by simp at free; obtain ⟨a,b,c,d⟩ := free; simp [a,b,c,d,eq])]
      simp [callee,View.put,Ne.symm eq]
  · rw [h.flags,first,freq]
  · have e0 : (0x123fde8 : Addr).toNat = 0x123fde8 := rfl
    have e16 : ((0x123fde8 : Addr)+16).toNat = 0x123fdf8 := by decide
    refine Frame.trans ?_ (h.frame.mono ?_)
    · exact Frame.afterWrite _ _ ret (Frame.refl _) (by decide)
        fun _ hp a b => hp ⟨by omega,by omega⟩
    · intro p hp a
      exact hp ⟨a.1,by have := a.2; omega⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin.Clock

copy_plain_replay Kernel.Proofs.CopyTeardown [
  Kernel.Proofs.Direct.SlotModel.NetRun.Admin.Clock.invokeA => Kernel.Proofs.Direct.SlotModel.NetRun.Admin.Clock.checkedInvoke,
  Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.readHeader => Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Copy.checkedHeader,
  Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.pseg => Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Copy.checkedSegment,
  Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.frontA => Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Copy.checkedFront,
  Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.replyProbe => Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Copy.checkedReplyProbe
] in Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.postBellPoll
