import Kernel.Proofs.SysCallAdminDestroyKeep
import Kernel.Proofs.DmaRunDestroyPollStep
import Kernel.Proofs.DmaRunFuture

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open NicAdmin (slot)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open scoped Service
openEnaInternals

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {x y : PlatformState} {k j h : Nat} {c : DestroyCommand} {m n : Ram} {d z : Ena.Device}

theorem markerBell (run : Bell w e sig 0x209e16 Reg.aqDb 0 k x j y)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (tail : (NicBar.Source.reg 0).value (view x) = BitVec.ofNat 32 (c.index + 1))
    (empty : x.nic.dev.ctrl.adminTail = none) (ready : NetRun.Destroy.Pending c (post x.nic.dev c))
    (clear : Marker c.index x.cpu.external) (next : Marker (c.index+1) x.cpu.external)
    (data : NetRun.Destroy.Bytes c x.cpu.external)
    (current : LivePoll x.nic.cfg x.nic.dev x.cpu.external) :
    Marker (c.index+1) y.cpu.external := by
  obtain ⟨_,m,a,acq,_,head,clean,issued,step,_,_⟩ :=
    run.admin_cut dma tail empty ready data current
  have start : Poll c.index a m := .inl ⟨head,clean,clear.frame acq⟩
  exact Marker.next start (next.frame acq) step issued.single

theorem markerPoll {i : Nat} (p : Polling h x) (mk : Marker (h+1) x.cpu.external)
    (path : Span e sig (Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.PollTick w e sig) i x j y) : Marker (h+1) y.cpu.external := by
  have small := p.small
  exact (p.later mk (Nat.lt_succ_self _) (by omega)
    (Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.acqSpan path)).2

end Kernel.Proofs.Direct.DmaRun

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Ena
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Direct.NicAdmin.Submit (Start Tail patch_frame)
open Kernel.Proofs.Direct.NanoTime (mhz)
open Kernel.Proofs.Direct.DmaRun (markerBell markerPoll)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6400000

omit [Kernel.Proofs.NetworkConfig] in
theorem tailInput {p : Addr} (l : 0x62a9e0 ≤ p.toNat) (u : p.toNat < 0x62a9e0 + 16/8) : Inputs p :=
  .inr (.inr (.inr (.inr (.inl (by unfold Direct.inBSS; omega)))))

omit [Kernel.Proofs.NetworkConfig] in
theorem tailInside {P : Addr → Prop}
    (hp : ∀ p : Addr, 0x62a9e0 ≤ p.toNat → p.toNat < 0x62a9e0 + 16/8 → P p) :
    Inside P 0x62a9e0 (16/8) := by
  have lit : (0x62a9e0 : Addr).toNat = 0x62a9e0 := rfl
  exact ⟨by rw [lit]; decide,by rw [lit]; decide,fun p l u => by rw [lit] at l u; exact hp p l u⟩

section Run
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k h : Nat}
  {b0 : PlatformState}

theorem adminRunPlanSplitPollNextCertified {bb : PlatformState} {r : Nat} {live : List RxCompletion} {c : DestroyCommand}
    {x : View} (handler : KernelHandler w e sig) (ready0 : HighCert.Ready w e b0)
    (state0 : KernelState b0) (call : Destroy.AtAdmin c 0x123fe90 x (view b0))
    (tail0 : memLoad (view b0).ram 0x62a9e0 16 = BitVec.ofNat 16 h) (hh : h < 13)
    (hidx : h = c.index) (down0 : ramReadU32 b0.cpu.external 0x62a9d8 = 0)
    (nz0 : mhz (view b0).ram ≠ 0)
    (maps0 : Kernel.Proofs.Direct.NicBar.Tables b0.cpu.external b0.cpu.CR3)
    (cut0 : Kernel.Proofs.Direct.NetRun.DenialVisit.AdminCut w e sig bb c r live k b0)
    (low : (Destroy.returnPc c).toNat < 2^30)
    (marker0 : DmaRun.Marker h (view b0).ram)
    (marker1 : DmaRun.Marker (h+1) (view b0).ram) :
    ∃ n, Resume.PlanCost e sig (fun t u v o =>
      AdminTick w e sig h t u v o ∧ RunService.Preserves e sig t u v o) n k b0 (fun fin d =>
      AdminDone w e sig bb c b0 k fin d ∧ AdminSplitSq w e sig bb c r live h k b0 fin d ∧
        Kept b0 d ∧ DataKept b0 d ∧
        memLoad d.cpu.external 0x62a9e0 16 = BitVec.ofNat 16 (h+1) ∧ DmaRun.Marker (h+1) d.cpu.external) := by
  have hw : valid w := cut0.boot.1
  have atAq : ∀ j c1, Span e sig (Kernel.Proofs.Direct.NetRun.DenialVisit.Leaf AdminP w e sig) k b0 j c1 →
      c1.cpu.RIP = 0x209db9 →
        RunService.Active e sig bb r live j c1 ∧ c1.nic.dev.ctrl.adminTail = none :=
    fun _ _ span _ => by
      have now := cut0.through (span.map fun _ _ _ _ _ s => .inl ⟨_,s⟩)
      exact ⟨now.active,by rw [← now.active.scheduled.actual]; exact now.idle.empty⟩
  obtain ⟨n1,p1⟩ := preBellRaw (k := k) handler ready0 state0 call tail0 hh hidx atAq
  obtain ⟨m1,total⟩ := RunGuardCold.Cost.bindVariable
    (p1.history.mapState
      (H := Kernel.Proofs.Direct.NetRun.DenialVisit.AdminCut w e sig bb c r live)
      (Q := fun t u v o => AdminTick w e sig h t u v o ∧ RunService.Preserves e sig t u v o)
      cut0 fun edge s cut =>
        let before := PreTick.beforeBell s
        ⟨⟨.inl s,cut.preserves before⟩,cut.advance edge before⟩)
    (S := fun fin d => AdminDone w e sig bb c b0 k fin d ∧ AdminSplitSq w e sig bb c r live h k b0 fin d ∧
        Kept b0 d ∧ DataKept b0 d ∧
        memLoad d.cpu.external 0x62a9e0 16 = BitVec.ofNat 16 (h+1) ∧ DmaRun.Marker (h+1) d.cpu.external) (by
    rintro l c3 ⟨⟨span1,lo1,c1,c2,y1,y2,y3,st,my1,post,my2,tl,my3,rd3,kc3,kept3,data3,_⟩,cut3⟩
    have F0 : Frame BellKeep (view b0).ram c3.cpu.external := rawFrame hh st my1 post my2 tl my3
    have M := midFrame hh my1 post my2 tl my3
    have reg3 : ∀ j (hj : j < 32), j ≠ 0 → j ≠ 1 → j ≠ 2 → (view c3).regs[j] = y1.regs[j] :=
      bellReg my1 post my2 tl my3
    have ax3 : c3.cpu.GPR[0] = bump (h+1) := by
      change (view c3).regs[0] = _
      rw [my3.regs]
      exact tl.value
    have dx3 : c3.cpu.GPR[1] = 0xa800002c := by
      change (view c3).regs[1] = _
      rw [my3.regs]
      exact tl.db
    have tailV : (NicBar.Source.reg 0).value (view c3) = BitVec.ofNat 32 (c.index + 1) := by
      change c3.cpu.GPR[0].setWidth 32 = _
      rw [ax3,bump,BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64),hidx]
    have B := cut3.idle.adminKernelPlanXCertified cut3.boot cut3.covered cut3.active
      (cut3.slotReady rd3 kc3 maps0 kept3) handler rd3 kc3 (my3.pc.trans tl.pc)
      (by change c3.cpu.GPR[1] = _; rw [dx3]; rfl)
      tailV
      ((Kernel.Proofs.Direct.MacLog.flag_frame (r := c3.cpu.external) (m := (view b0).ram)
        fun i => F0 _ (flagKeep i)).trans down0)
      cut3.pending data3
    obtain ⟨m2,total2⟩ := RunGuardCold.Cost.bindVariable
      (B.history.map
        (Q := fun t u v o => AdminTick w e sig h t u v o ∧ RunService.Preserves e sig t u v o)
        (fun _ _ _ _ _ s => ⟨.inr (.inl s.1),s.2⟩))
      (S := fun fin d => AdminDone w e sig bb c b0 k fin d ∧ AdminSplitSq w e sig bb c r live h k b0 fin d ∧
        Kept b0 d ∧ DataKept b0 d ∧
        memLoad d.cpu.external 0x62a9e0 16 = BitVec.ofNat 16 (h+1) ∧ DmaRun.Marker (h+1) d.cpu.external) (by
      rintro j y ⟨_,_,res,bell,⟨l',lo',jeq,dc⟩,hist,noUser,headLe,act,held⟩
      have vr : (view y).regs = (view c3).regs := res.regs
      have Bf := bellFrame bell
      have T : Frame (fun p => BellKeep p ∧ ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) (view b0).ram y.cpu.external :=
        (F0.mono fun _ hp => hp.1).trans (Bf.mono fun _ hp => ⟨hp.1.1,hp.2⟩)
      have lit : (0x20d200 : Addr).toNat = 0x20d200 := rfl
      have nzY : mhz (view y).ram ≠ 0 := by
        have eq : memLoad y.cpu.external 0x20d200 64 = memLoad (view b0).ram 0x20d200 64 :=
          T.load (n := 64) ⟨by decide,by decide,fun p l u => by
            rw [lit] at l u
            exact ⟨⟨.inr (.inr (.inl ⟨by omega,by omega⟩)),
              fun w => by unfold PollArea Window at w; omega,
              fun w => by unfold Window at w; omega⟩,lowNotNic hw (by omega)⟩⟩
        unfold mhz at nz0 ⊢
        rw [show (view y).ram = y.cpu.external from rfl,eq]
        exact nz0
      have retW : memLoad (view y).ram 0x123fe48 64 = Destroy.returnPc c := by
        have lit2 : (0x123fe48 : Addr).toNat = 0x123fe48 := rfl
        show memLoad y.cpu.external _ 64 = _
        rw [savedWord (a := 0x123fe48) hw st M Bf (by decide) (by decide),
          (spillFrame (view b0)).load (n := 64) ⟨by decide,by decide,fun p l u w => by
            rw [lit2] at l u
            unfold Window at w
            omega⟩]
        have e72 : (0x123fe90 : Addr) - 72 = 0x123fe48 := by decide
        have word := call.word
        rw [e72] at word
        exact word
      obtain ⟨n3,P3⟩ := postBellPoll (k := j) handler hh res.ready res.kernel res.pc
        (by rw [vr,reg3 4 (by decide) (by decide) (by decide) (by decide),st.sp]; decide)
        (by rw [vr,reg3 5 (by decide) (by decide) (by decide) (by decide),st.bp]; decide)
        (by rw [vr,reg3 3 (by decide) (by decide) (by decide) (by decide),st.owner])
        (by rw [vr,reg3 12 (by decide) (by decide) (by decide) (by decide),st.reply,call.reply]; decide)
        (by rw [vr,reg3 13 (by decide) (by decide) (by decide) (by decide),st.tag])
        (by rw [vr,reg3 14 (by decide) (by decide) (by decide) (by decide),st.count,call.spins]; decide)
        nzY retW low
      refine ⟨n3,(P3.history.map
        (Q := fun t u v o => AdminTick w e sig h t u v o ∧ RunService.Preserves e sig t u v o)
        (fun _ _ _ _ edge s =>
          let q := PollTick.guarded hw edge s
          ⟨.inr (.inr s),q.cpu.preserves q.empty q.register⟩)).weaken ?_⟩
      rintro fin d ⟨spanP,loP,ret,success⟩
      have sv := spillSaved (view b0)
      have sw : ∀ a : Addr, 0x123fe18 ≤ a.toNat → a.toNat + 8 ≤ 0x123fe50 →
          memLoad (view y).ram a 64 = memLoad (Direct.EntryRestore.Nic.Wait.spill 0x123fe48 (view b0)) a 64 :=
        fun a lo hi => savedWord hw st M Bf lo hi
      refine ⟨⟨ret.ready,ret.state,ret.ip,ret.sp,
        ret.bx.trans ((sw 0x123fe18 (by decide) (by decide)).trans sv.1),
        ret.r12.trans ((sw 0x123fe20 (by decide) (by decide)).trans sv.2.1),
        ret.r13.trans ((sw 0x123fe28 (by decide) (by decide)).trans sv.2.2.1),
        ret.r14.trans ((sw 0x123fe30 (by decide) (by decide)).trans sv.2.2.2.1),
        ret.r15.trans ((sw 0x123fe38 (by decide) (by decide)).trans sv.2.2.2.2.1),
        ret.bp.trans ((sw 0x123fe40 (by decide) (by decide)).trans sv.2.2.2.2.2),
        T.trans (ret.frame.mono fun _ hp => ⟨hp.1.1,hp.1.2.1⟩),
        ⟨l',Nat.le_trans (Nat.le_trans (Nat.le_add_right k n1) lo1) lo',
          by rw [jeq] at loP; omega,dc,jeq ▸ hist⟩⟩,?_⟩
      have mark3 : DmaRun.Marker c.index c3.cpu.external :=
        markerAt cut0 span1 (hidx ▸ marker0)
      rw [hidx] at success
      have keepP : Kept y d ∧ DataKept y d :=
        spanP.fold (fun _ z => Kept y z ∧ DataKept y z) ⟨.refl _,.refl _⟩
          (fun _ _ _ _ old _ step => ⟨old.1.trans (pollKept hw step).1,old.2.trans (pollKept hw step).2⟩)
      have data1 : DataKept b0 c3 :=
        span1.fold (fun _ z => DataKept b0 z) (.refl _)
          (fun _ _ _ _ old _ step => old.trans (preData hw step))
      refine ⟨⟨⟨l,c3,j,y,span1,my3.pc.trans tl.pc,cut3,data3,tailV,mark3,res,bell,⟨l',lo',jeq,dc⟩,hist,noUser,headLe,act,held,
        spanP⟩,success (bell.destroyPoll cut3 tailV data3 mark3)⟩,
        kept3.trans (res.kept.trans keepP.1),data1.trans (res.data.trans keepP.2),?_,?_⟩
      ·
        have t3 : memLoad c3.cpu.external 0x62a9e0 16 = BitVec.ofNat 16 (h+1) := by
          show memLoad (view c3).ram 0x62a9e0 16 = _
          rw [my3.mem.load (n := 16) (tailInside fun _ l u => by
            first | exact tailInput l u | exact .inl (tailInput l u)),tl.ram]
          exact memLoad_memStore_same _ _ _ (by decide) (by decide)
        have ty : memLoad y.cpu.external 0x62a9e0 16 = memLoad c3.cpu.external 0x62a9e0 16 :=
          Bf.load (n := 16) (tailInside fun _ l u => ⟨tailInput l u,lowNotNic hw (by omega)⟩)
        have td : memLoad d.cpu.external 0x62a9e0 16 = memLoad (view y).ram 0x62a9e0 16 :=
          ret.frame.load (n := 16) (tailInside fun _ l u => ⟨tailInput l u,fun ar => by
            have := ar.1; omega⟩)
        exact td.trans (ty.trans t3)
      ·
        have next3 : DmaRun.Marker (c.index+1) c3.cpu.external :=
          markerAt cut0 span1 (hidx ▸ marker1)
        have empty3 := cut3.idle.empty
        rw [cut3.active.scheduled.actual] at empty3
        have nextY := markerBell bell cut3.active.scheduled.dma tailV empty3 cut3.pending mark3 next3 data3
          (.idle empty3 cut3.active.programmed cut3.active.rxReady.toProgrammed cut3.active.rxReady.cqId)
        have pollY := bell.destroyPoll cut3 tailV data3 mark3
        rw [hidx]
        exact markerPoll pollY nextY spanP)
    exact ⟨_,total2⟩)
  exact ⟨_,total⟩

theorem adminRunSplitPollNextCertified {bb : PlatformState} {r : Nat} {live : List RxCompletion} {c : DestroyCommand}
    {x : View} (handler : KernelHandler w e sig) (ready0 : HighCert.Ready w e b0)
    (state0 : KernelState b0) (call : Destroy.AtAdmin c 0x123fe90 x (view b0))
    (tail0 : memLoad (view b0).ram 0x62a9e0 16 = BitVec.ofNat 16 h) (hh : h < 13)
    (hidx : h = c.index) (down0 : ramReadU32 b0.cpu.external 0x62a9d8 = 0)
    (nz0 : mhz (view b0).ram ≠ 0)
    (maps0 : Kernel.Proofs.Direct.NicBar.Tables b0.cpu.external b0.cpu.CR3)
    (cut0 : Kernel.Proofs.Direct.NetRun.DenialVisit.AdminCut w e sig bb c r live k b0)
    (low : (Destroy.returnPc c).toNat < 2^30)
    (marker0 : DmaRun.Marker h (view b0).ram)
    (marker1 : DmaRun.Marker (h+1) (view b0).ram)
    (mem : restricted w b0.cpu.external)
    (active : c6iMetalLayout.activeSlotOfCR3 b0.cpu.CR3 = some 0) :
    ∃ n, Resume.PlanCost e sig (fun t u v o =>
      AdminTickS w e sig h k t u v o ∧ RunService.Preserves e sig t u v o) n k b0 (fun fin d =>
      AdminDone w e sig bb c b0 k fin d ∧ AdminSplitSq w e sig bb c r live h k b0 fin d ∧
        Kept b0 d ∧ DataKept b0 d ∧
        memLoad d.cpu.external 0x62a9e0 16 = BitVec.ofNat 16 (h+1) ∧ DmaRun.Marker (h+1) d.cpu.external) := by
  have hw : valid w := cut0.boot.1
  obtain ⟨n,plan⟩ := adminRunPlanSplitPollNextCertified
    handler ready0 state0 call tail0 hh hidx down0 nz0 maps0 cut0 low marker0 marker1
  refine ⟨n,((SysTransition.costCarry
    (X := fun t a _ _ => restricted w a.cpu.external ∧
      c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some 0 ∧ k ≤ t)
    (H := fun j y => restricted w y.cpu.external ∧
      c6iMetalLayout.activeSlotOfCR3 y.cpu.CR3 = some 0 ∧ k ≤ j)
    plan ⟨mem,active,Nat.le_refl k⟩ ?_).map
    (fun _ _ _ _ _ s => ⟨⟨s.1.1,s.2⟩,s.1.2⟩)).weaken fun out => out.1⟩
  intro t a d o _ chk ⟨hm,act,le⟩
  have ck := chk.1.checked (b := bb) hw hm act
  exact ⟨⟨hm,act,le⟩,hm.frame (ck.1.step.frame.mono fun _ hp => .inr (.inr hp)),
    by rw [chk.1.root]; exact act,by omega⟩

end Run

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low
