import Kernel.Proofs.NicAdminMacFollowRxCheck
import Kernel.Proofs.NicAdminMacTrapSlot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (RxEdge WithRx MemProtected)
open Kernel.Proofs.Direct.SlotModel.ForkTame (ServiceByte SlotLocal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop} {K : Addr → Prop}
  {n m k : Nat} {x : View} {Q : View → Prop} {b c model : PlatformState} {o : StepObs}
  {pc : Addr} {op : Form}

theorem Witness.protectedStep (h : Witness D J w e sig k b c o x pc op)
    (site : Site D pc op) (loc : ∀ y, SlotLocal op y)
    (off : ∀ sample q v, (q,v) ∈ (op.eval x sample).write.journal → ¬ ServiceByte q)
    (hb : Booted pin w e model) (actual : traceWith e sig model k = b) :
    Kernel.Proofs.Checked.Transport.protectedStep e (raiseSignal (sig k) b) := by
  obtain ⟨t,issued,svc⟩ := h.bus
  refine ⟨?_,?_,?_⟩
  · intro q v mem
    rw [issued.log] at mem
    exact off _ q v mem
  · intro y r edge
    obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (edge.symm.trans svc.exactStep)
    have fr := svc.frame
    rw [issued.ram,(raised_fields (sig k) b).2.2.2.2.1] at fr
    rw [(raised_fields (sig k) b).2.2.2.2.1]
    exact (SlotModel.SysTransition.journalFrame _ (off _)).trans
      (fr.mono fun _ hit nic => RunSecurity.nic_outside_slot hb.1
        (nicAsyncDmaMemory_subset_nicMemory hb.1.1.nicMmioBaseValid nic) 0 hit)
  · intro m _ same
    obtain ⟨t',u,step,alt,rel⟩ :=
      ForkTame.Replay.memory h.ready h.clear site h.ip h.same h.guard loc m same
    have local' : RunSecurity.LocalService w e (raiseSignal (sig k) b) t'.external.ram := by
      rw [← actual]
      exact DmaRun.locality_at hb sig k _
    obtain ⟨obs,agree⟩ := RunSecurity.complete_local (RunSecurity.replacement same) rel
      (fun _ hit nic => RunSecurity.nic_outside_slot hb.1 nic 0 hit) local'
    refine ⟨?_,_,_,step.ram,alt.ram,rel.ram⟩
    change StepResultAgreesOutside (c6iMetalLayout.slotRange 0).contains
      (Kernel.Proofs.Checked.Platform.step e (raiseSignal (sig k) b))
      (Kernel.Proofs.Checked.Platform.step e (RunSecurity.replaceRam (raiseSignal (sig k) b) m))
    rw [step.retire,alt.retire]
    exact ⟨obs,agree⟩

def SlotEdgeK (C : Prop) (D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => C → MemProtected w e sig k a ∨
    (∃ x pc op, Witness D J w e sig k a c o x pc op ∧ SlotModel.Site pc op) ∨
    KernelPauseStep w e sig k a c o

def TameCheckS (C : Prop) (K D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => TameCheck C K w e sig k a c o ∧ SlotEdgeK C D J w e sig k a c o

theorem ATrackS.code (h : ATrackS w C K D J n x Q) (safe : Protects w J) :
    KernelCode D J w e sig (TameCheckS C K D J w e sig) n x Q := by
  induction h with
  | done p => exact .done p
  | @issue n x _ pc op s eq g st t _ ih =>
    let origin : Origin D J x pc op := .direct s
    have pub : PublicAt w D x op :=
      (Kernel.Proofs.Direct.HighCert.Public.direct s.stable).atView origin.stable
    exact .step origin
      (fun step => ⟨⟨⟨⟨step.live safe pub,fun _ => SlotModel.SysTransition.readsDirect step s⟩,
        fun p v mem => by
          obtain ⟨_,issued,_⟩ := step.bus
          rw [issued.log] at mem
          exact st _ p v mem⟩,step.tame t.1⟩,fun _ => .inr (.inl ⟨x,pc,op,step,s⟩)⟩)
      eq g (fun sample _ => ih sample)
  | @memory n x _ pc op site pub slot off eq g log st t _ ih =>
    let origin : Origin D J x pc op := .memory site log
    have pubAt : PublicAt w D x op := pub.atView site.stable
    exact .step origin
      (fun step => ⟨⟨⟨⟨step.live safe pubAt,fun c =>
        SlotModel.SysTransition.readsMemory step site (fun _ _ _ => (slot c _).page)⟩,
        fun p v mem => by
          obtain ⟨_,issued,_⟩ := step.bus
          rw [issued.log] at mem
          exact st _ p v mem⟩,step.tame t.1⟩,
        fun c => .inl fun _ hb act => step.protectedStep site (slot c) (off c) hb act⟩)
      eq g (fun sample _ => ih sample)

omit [Kernel.Proofs.NetworkConfig] in
theorem ATrackS.cut (h : ATrackS w C K D J (m+1) x Q) :
    ATrackS w C K D J 1 x (fun z => ATrackS w C K D J m z Q) := by
  cases h with
  | issue site eq g st t cont => exact .issue site eq g st t fun s => .done (cont s)
  | memory site pub slot off eq g log st t cont =>
    exact .memory site pub slot off eq g log st t fun s => .done (cont s)

def ACursorS (C : Prop) (D : Addr → Prop) (J : Addr → UInt8 → Prop) (K : Addr → Prop)
    (w : InitialWorld) (e : PlatformEnv) (start : PlatformState) (I : Resume.Post)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n i b => Ready w e b ∧ KernelState b ∧ Kept start b ∧ DataKept start b ∧ I i b ∧
    ∃ x, ATrackS w C K D J n x Q ∧ Direct.HighCert.Matches D x (view b) ∧
      Frame (Resume.StableByte w) x.ram b.cpu.external

theorem ATrackS.follow {I : Resume.Post} {i : Nat} {b : PlatformState}
    (proof : ATrackS w C K D J n x Q) (safe : Protects w J)
    (handler : KernelHandler w e sig) (ready : Ready w e b) (state : KernelState b)
    (same : Direct.HighCert.Matches D x (view b))
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (policy : Policy e sig (Trace D J w e sig) D I) (inv : I i b)
    (pause : ∀ {k a c o}, KernelPauseStep w e sig k a c o → StoresAvoid K e sig k a) :
    Resume.PlanCost e sig
      (WithRx (NanoTime.Sys.WithControl (KernelCode.Checked D J w e sig (TameCheckS C K D J w e sig))))
      n i b (fun j c => I j c ∧ KernelResult D w e b Q c) := by
  have start : ACursorS C D J K w e b I Q n i b := ⟨ready,state,.refl _,.refl _,inv,x,proof,same,fr⟩
  refine .segment (Inv := ACursorS C D J K w e b I Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start ?_ ?_ id (fun step => step)
    (fun done => done) ?_
  · intro m k a cur more blocked
    obtain ⟨h,sa,prior,data,ia,y,code,hy,fy⟩ := cur
    obtain ⟨q,rfl⟩ : ∃ q, m = q+1 := ⟨m-1,by omega⟩
    have rx := code.toC.headRx
    have cur' : KernelCode.Cursor D J w e sig (TameCheckS C K D J w e sig) b I
        (fun z => ATrackS w C K D J q z Q) 1 k a :=
      ⟨h,sa,prior,data,ia,y,code.cut.code safe,hy,fy⟩
    have text := NanoTime.Sys.cursorText cur' (by decide)
    obtain ⟨m',c,o,mv,edge,chk,⟨post,sc,prior',data',inv',z,last,hz,fz⟩,carry⟩ :=
      KernelCode.normal policy cur' (by decide) blocked
    obtain rfl : m' = 0 := by omega
    cases last with
    | done fin =>
      exact ⟨q,c,o,rfl,edge,⟨⟨chk,⟨fun _ => text,h.masked⟩⟩,rxEdge_of_site hy rx⟩,
        ⟨post,sc,prior',data',inv',z,fin,hz,fz⟩,carry⟩
  · intro m k a cur more go
    obtain ⟨h,sa,prior,data,ia,y,code,hy,fy⟩ := cur
    obtain ⟨q,rfl⟩ : ∃ q, m = q+1 := ⟨m-1,by omega⟩
    have rx := code.toC.headRx
    have cur' : KernelCode.Cursor D J w e sig (TameCheckS C K D J w e sig) b I
        (fun z => ATrackS w C K D J q z Q) 1 k a :=
      ⟨h,sa,prior,data,ia,y,code.cut.code safe,hy,fy⟩
    have text := NanoTime.Sys.cursorText cur' (by decide)
    have skipA : Kernel.Proofs.Registry.PC.skip a := fun eq =>
      code.toP.headSkip (hy.pc.symm.trans eq)
    obtain ⟨d,c,o,r,p⟩ := handler h.toReady sa.segments text go
    obtain ⟨post,kept,inv',res⟩ := KernelCode.resume p h policy ia
    have skipD : Kernel.Proofs.Registry.PC.skip d := by
      intro eq
      rw [p.trip.delivery.rip] at eq
      exact absurd eq (by decide)
    have rxD : d.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
      rw [p.trip.delivery.rip]
      decide
    have en : KernelPauseStep w e sig k a d o := ⟨.enter h sa.segments (phase p),.enter p⟩
    have lv : KernelPauseStep w e sig (k+1) d c r := ⟨.leave h sa.segments (phase p),.leave p⟩
    exact ⟨_,c,p.trip.detour
        ⟨⟨⟨.pause en,TameCheck.pause en (pause en) skipA,fun _ => .inr (.inr en)⟩,
          ⟨fun _ => text,h.masked⟩⟩,rxEdge_of_site hy rx⟩
        ⟨⟨⟨.pause lv,TameCheck.pause lv (pause lv) skipD,fun _ => .inr (.inr lv)⟩,
          NanoTime.Sys.pauseLeaveControl p⟩,.inl rxD⟩,
      ⟨post,p.kernel sa,prior.trans kept,data.trans p.data,inv',y,code,hy.trans res,
        fy.trans p.trip.restore.frame⟩,p.consumes⟩
  · rintro _ _ _ rfl ⟨post,sc,kept,data,inv',y,fin,rel,frame⟩
    cases fin with
    | done result => exact ⟨inv',post,sc,kept,data,y,result,rel,frame⟩

theorem slotEdgeK_of {a : PlatformState}
    (h : WithRx (NanoTime.Sys.WithControl (KernelCode.Checked D J w e sig (TameCheckS C K D J w e sig)))
      k a c o) : SlotEdgeK C D J w e sig k a c o :=
  h.1.1.2.2

end Kernel.Proofs.Direct.SlotModel.HighCert
