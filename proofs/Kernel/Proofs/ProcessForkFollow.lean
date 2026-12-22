import Kernel.Proofs.ProcessForkTrack

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop} {K : Addr → Prop}
  {n m : Nat} {x : View} {Q : View → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem ForkTrackF.cut (h : ForkTrackF w C D J K (m+1) x Q) :
    FTrackL w C D J K 1 x (fun z => ForkTrackF w C D J K m z Q) := by
  cases h with
  | issue site skip mx eq g st cont => exact .issue site skip.1 mx eq g st fun s => .done (cont s)
  | memory site pub priv skip mx eq g log st cont =>
    exact .memory site pub (fun h y => (priv h y).page) skip.1 mx eq g log st fun s => .done (cont s)

omit [Kernel.Proofs.NetworkConfig] in
theorem ForkTrackF.headAway (h : ForkTrackF w C D J K (m+1) x Q) :
    ProcessFiles.Before x.pc := by
  cases h with
  | issue _ skip _ eq _ _ _ => rw [eq]; exact skip.2
  | memory _ _ _ skip _ eq _ _ _ _ => rw [eq]; exact skip.2

omit [Kernel.Proofs.NetworkConfig] in
theorem ForkTrackF.one (h : ForkTrackF w C D J K 1 x Q) : FTrackL w C D J K 1 x Q := by
  apply h.cut.weaken
  intro _ tail
  cases tail with
  | done p => exact p

theorem ForkTrackF.replay {i : Nat} {b : PlatformState}
    (h : ForkTrackF w C D J K (m+1) x Q) (ready : Ready w e b)
    (same : Direct.HighCert.Matches D x (view b)) (blocked : ¬ Resume.Eligible sig i b)
    (hc : C) : ForkTame.Replay e (raiseSignal (sig i) b) := by
  have raised := ready.raise (sig i)
  have clear : ¬ Resume.Pending (raiseSignal (sig i) b) :=
    fun p => blocked ⟨p,raised.free,raised.run.movss⟩
  cases h with
  | @issue _ _ _ pc op site _ _ ip g _ _ =>
    obtain ⟨guard,_⟩ := site.stable same.direct g
    have rip : b.cpu.RIP = pc := same.pc.trans ip
    have here : SlotModel.Site b.cpu.RIP op := by rw [rip]; exact site
    obtain ⟨_,_,_,_,_,_,_,_,issue,_⟩ :=
      SlotModel.ordinary (sig := sig) (i := i) ready.toReady clear here guard
    exact .uniform issue.uniform
  | memory site _ localOp _ _ ip g _ _ _ =>
    exact .memory ready clear site ip same g (localOp hc)

def ForkCursorF (C : Prop) (D : Addr → Prop) (J : Addr → UInt8 → Prop) (K : Addr → Prop)
    (w : InitialWorld) (e : PlatformEnv) (start : PlatformState) (I : Resume.Post)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n i b => Ready w e b ∧ KernelState b ∧ Kept start b ∧ DataKept start b ∧ I i b ∧
    ∃ x, ForkTrackF w C D J K n x Q ∧ Direct.HighCert.Matches D x (view b) ∧
      Frame (Resume.StableByte w) x.ram b.cpu.external

theorem ForkTrackF.follow {I : Resume.Post} {i : Nat} {b : PlatformState}
    (proof : ForkTrackF w C D J K n x Q) (safe : Protects w J)
    (handler : KernelHandler w e sig) (ready : Ready w e b) (state : KernelState b)
    (same : Direct.HighCert.Matches D x (view b))
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (policy : Policy e sig (Trace D J w e sig) D I) (inv : I i b)
    (pause : ∀ {k a c o}, KernelPauseStep w e sig k a c o → StoresAvoid K e sig k a) :
    ProcessFiles.Ordinary.Cost e sig
      (ForkControl C e sig (KernelCode.Checked D J w e sig (LoggedCheck C K w e sig))) n i b
      (fun j c => I j c ∧ KernelResult D w e b Q c) := by
  have start : ForkCursorF C D J K w e b I Q n i b := ⟨ready,state,.refl _,.refl _,inv,x,proof,same,fr⟩
  refine .segment (Inv := ForkCursorF C D J K w e b I Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start ?_ ?_ id (fun step => step)
    (fun done => done) ?_
  · intro m k a cur more blocked
    obtain ⟨h,sa,prior,data,ia,y,code,hy,fy⟩ := cur
    obtain ⟨q,rfl⟩ : ∃ q, m = q+1 := ⟨m-1,by omega⟩
    have away : ProcessFiles.Before a.cpu.RIP := by
      rw [show a.cpu.RIP = y.pc from hy.pc]
      exact code.headAway
    have cur' : KernelCode.Cursor D J w e sig (LoggedCheck C K w e sig) b I
        (fun z => ForkTrackF w C D J K q z Q) 1 k a :=
      ⟨h,sa,prior,data,ia,y,code.cut.code safe,hy,fy⟩
    have text := NanoTime.Sys.cursorText cur' (by decide)
    obtain ⟨m',c,o,mv,edge,chk,⟨post,sc,prior',data',inv',z,last,hz,fz⟩,carry⟩ :=
      KernelCode.normal policy cur' (by decide) blocked
    obtain rfl : m' = 0 := by omega
    cases last with
    | done fin =>
      exact ⟨q,c,o,rfl,edge,⟨⟨chk,⟨fun _ => text,h.masked⟩,away.1,
          code.replay h hy blocked⟩,away.2⟩,
        ⟨post,sc,prior',data',inv',z,fin,hz,fz⟩,carry⟩
  · intro m k a cur more go
    obtain ⟨h,sa,prior,data,ia,y,code,hy,fy⟩ := cur
    obtain ⟨q,rfl⟩ : ∃ q, m = q+1 := ⟨m-1,by omega⟩
    have away : ProcessFiles.Before a.cpu.RIP := by
      rw [show a.cpu.RIP = y.pc from hy.pc]
      exact code.headAway
    have cur' : KernelCode.Cursor D J w e sig (LoggedCheck C K w e sig) b I
        (fun z => ForkTrackF w C D J K q z Q) 1 k a :=
      ⟨h,sa,prior,data,ia,y,code.cut.code safe,hy,fy⟩
    have text := NanoTime.Sys.cursorText cur' (by decide)
    have skipA : Kernel.Proofs.Registry.PC.skip a := fun eq => code.cut.headSkip (hy.pc.symm.trans eq)
    obtain ⟨d,c,o,r,p⟩ := handler h.toReady sa.segments text go
    obtain ⟨post,kept,inv',res⟩ := KernelCode.resume p h policy ia
    have skipD : Kernel.Proofs.Registry.PC.skip d := by
      intro eq
      rw [p.trip.delivery.rip] at eq
      exact absurd eq (by decide)
    have otherD : ProcessFiles.Before d.cpu.RIP := by
      unfold ProcessFiles.Before
      rw [p.trip.delivery.rip]
      decide
    have en : KernelPauseStep w e sig k a d o := ⟨.enter h sa.segments (phase p),.enter p⟩
    have lv : KernelPauseStep w e sig (k+1) d c r := ⟨.leave h sa.segments (phase p),.leave p⟩
    exact ⟨_,c,p.trip.detour
        ⟨⟨⟨.pause en,LoggedCheck.pause en (pause en) skipA⟩,⟨fun _ => text,h.masked⟩,
          away.1,fun _ => ForkTame.Replay.pause en⟩,away.2⟩
        ⟨⟨⟨.pause lv,LoggedCheck.pause lv (pause lv) skipD⟩,NanoTime.Sys.pauseLeaveControl p,otherD.1,
          fun _ => ForkTame.Replay.pause lv⟩,otherD.2⟩,
      ⟨post,p.kernel sa,prior.trans kept,data.trans p.data,inv',y,code,hy.trans res,
        fy.trans p.trip.restore.frame⟩,p.consumes⟩
  · rintro _ _ _ rfl ⟨post,sc,kept,data,inv',y,fin,rel,frame⟩
    cases fin with
    | done result => exact ⟨inv',post,sc,kept,data,y,result,rel,frame⟩

end Kernel.Proofs.Direct.SlotModel.HighCert

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.HighCert (ForkTrackF LoggedCheck KernelPauseStep KernelCode)
open Direct.UserImage (journal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {p c : Fin 16}
  {x : View} {K : Addr → Prop} {T : Check} {Q : View → Prop} {I : Resume.Post}
  {i : Nat} {b : PlatformState}

theorem singleStoreF (proof : ForkTrackF w (p ≠ 0) (fun _ => False) (journal c) K 1 x Q)
    (handler : KernelHandler w e sig) (ready : HighCert.Ready w e b) (state : KernelState b)
    (same : Direct.HighCert.Matches (fun _ => False) x (view b))
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (policy : HighCert.Policy e sig (HighCert.Trace (fun _ => False) (journal c) w e sig) (fun _ => False) I)
    (inv : I i b)
    (paused : ∀ {k a d o}, CopyLog w e sig p c k a d o → T k a d o)
    (ordinary : ∀ {k a d o}, ForkLog K w e sig p c k a d o → Direct.Matches x (view a) →
      ∀ y, Q y → Direct.Matches y (view d) → T k a d o) :
    ProcessFiles.Ordinary.Cost e sig T 1 i b
      (fun j d => I j d ∧ HighCert.KernelResult (fun _ => False) w e b Q d) := by
  let J := journal c
  let D : Addr → Prop := fun _ => False
  have code := proof.one.code (e := e) (sig := sig) (Direct.UserImage.journal_protects ready.world c)
  refine Live.single (G := Resume.Eligible sig)
    (I := fun k a => HighCert.Ready w e a ∧ KernelState a ∧ Kept b a ∧ DataKept b a ∧
      I k a ∧ Direct.HighCert.Matches D x (view a) ∧ Frame (Resume.StableByte w) x.ram a.cpu.external)
    ⟨ready,state,.refl _,.refl _,inv,same,fr⟩ ?_ ?_
  · rintro k a _ _ ⟨h,sa,prior,data,ia,hy,fy⟩ blocked
    have away : ProcessFiles.Before a.cpu.RIP := by
      rw [show a.cpu.RIP = x.pc from hy.pc]
      exact proof.headAway
    have cur : KernelCode.Cursor D J w e sig (LoggedCheck (p ≠ 0) K w e sig) b I Q 1 k a :=
      ⟨h,sa,prior,data,ia,x,code,hy,fy⟩
    have text := NanoTime.Sys.cursorText cur (by decide)
    obtain ⟨m,d,o,mv,edge,chk,⟨post,sd,prior',data',inv',z,last,hz,fz⟩,carry⟩ :=
      KernelCode.normal policy cur (by decide) blocked
    obtain rfl : m = 0 := by omega
    cases last with
    | done result =>
      exact ⟨d,o,edge,⟨ordinary ⟨chk,⟨fun _ => text,h.masked⟩,
        away.1,proof.replay h hy blocked⟩ hy.direct z result hz.direct,away.2⟩,
        ⟨inv',post,sd,prior',data',z,result,hz,fz⟩,carry⟩
  · rintro k a _ _ ⟨h,sa,prior,data,ia,hy,fy⟩ go
    have away : ProcessFiles.Before a.cpu.RIP := by
      rw [show a.cpu.RIP = x.pc from hy.pc]
      exact proof.headAway
    have cur : KernelCode.Cursor D J w e sig (LoggedCheck (p ≠ 0) K w e sig) b I Q 1 k a :=
      ⟨h,sa,prior,data,ia,x,code,hy,fy⟩
    have text := NanoTime.Sys.cursorText cur (by decide)
    have skipA : Kernel.Proofs.Registry.PC.skip a := fun eq => proof.cut.headSkip (hy.pc.symm.trans eq)
    obtain ⟨d,z,o,r,trip⟩ := handler h.toReady sa.segments text go
    obtain ⟨post,kept,inv',res⟩ := KernelCode.resume trip h policy ia
    have skipD : Kernel.Proofs.Registry.PC.skip d := by
      intro eq
      rw [trip.trip.delivery.rip] at eq
      exact absurd eq (by decide)
    have otherD : ProcessFiles.Before d.cpu.RIP := by
      unfold ProcessFiles.Before
      rw [trip.trip.delivery.rip]
      decide
    have en : KernelPauseStep w e sig k a d o := ⟨.enter h sa.segments (HighCert.phase trip),.enter trip⟩
    have lv : KernelPauseStep w e sig (k+1) d z r := ⟨.leave h sa.segments (HighCert.phase trip),.leave trip⟩
    exact ⟨_,z,trip.trip.detour
        ⟨paused ⟨⟨.pause en,LoggedCheck.pause en (pauseAvoid en) skipA⟩,⟨fun _ => text,h.masked⟩,
          away.1,fun _ => ForkTame.Replay.pause en⟩,away.2⟩
        ⟨paused ⟨⟨.pause lv,LoggedCheck.pause lv (pauseAvoid lv) skipD⟩,NanoTime.Sys.pauseLeaveControl trip,otherD.1,
          fun _ => ForkTame.Replay.pause lv⟩,otherD.2⟩,
      ⟨post,trip.kernel sa,prior.trans kept,data.trans trip.data,inv',hy.trans res,
        fy.trans trip.trip.restore.frame⟩,trip.consumes⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
