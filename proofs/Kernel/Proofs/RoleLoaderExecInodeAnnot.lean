import Kernel.Proofs.FamilyForkTameFollow
import Kernel.Proofs.FamilyVmMapLoggedMac
import Kernel.Proofs.HighCertPublicTrack

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.StackCopy (Tame)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {C : Prop} {D : Addr → Prop} {J J' : Addr → UInt8 → Prop} {K : Addr → Prop}
  {n m : Nat} {x : View} {Q : View → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem tame_of_logged {pc : Addr} {op : Form} (skip : pc ≠ KernelLinkMap.pinned.execCloexecPc)
    (mx : ∀ s, (op.book s).MXCSR = s.MXCSR) : Tame pc op :=
  ⟨skip,fun s v => by rw [mx s]; exact v⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem FTrackL.tameP (h : FTrackL w C D J K n x Q) : ATrackTP w C K D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue site skip mx eq g st _ ih => exact .issue site eq g st (tame_of_logged skip mx) ih
  | memory site pub priv skip mx eq g log st _ ih =>
    exact .memory site pub priv eq g log st (tame_of_logged skip mx) ih

omit [Kernel.Proofs.NetworkConfig] in
theorem ATrackTP.cut (h : ATrackTP w C K D J (m+1) x Q) :
    ATrackTP w C K D J 1 x (fun z => ATrackTP w C K D J m z Q) := by
  cases h with
  | issue site eq g st t cont => exact .issue site eq g st t fun s => .done (cont s)
  | memory site pub priv eq g log st t cont =>
    exact .memory site pub priv eq g log st t fun s => .done (cont s)

omit [Kernel.Proofs.NetworkConfig] in
theorem ATrackTP.headSkip (h : ATrackTP w C K D J (m+1) x Q) :
    x.pc ≠ KernelLinkMap.pinned.execCloexecPc := by
  cases h with
  | issue _ eq _ _ t _ => rw [eq]; exact t.1
  | memory _ _ _ eq _ _ _ t _ => rw [eq]; exact t.1

theorem ATrackTP.code (h : ATrackTP w C K D J n x Q) (safe : Protects w J) :
    KernelCode D J w e sig (TameCheck C K w e sig) n x Q := by
  induction h with
  | done p => exact .done p
  | @issue n x _ pc op s eq g st t _ ih =>
    let origin : Origin D J x pc op := .direct s
    have pub : PublicAt w D x op :=
      (Kernel.Proofs.Direct.HighCert.Public.direct s.stable).atView origin.stable
    exact .step origin
      (fun step => ⟨⟨⟨step.live safe pub,fun _ => SlotModel.SysTransition.readsDirect step s⟩,
        fun p v mem => by
          obtain ⟨_,issued,_⟩ := step.bus
          rw [issued.log] at mem
          exact st _ p v mem⟩,step.tame t⟩)
      eq g (fun sample _ => ih sample)
  | @memory n x _ pc op site pub priv eq g log st t _ ih =>
    let origin : Origin D J x pc op := .memory site log
    have pubAt : PublicAt w D x op := pub.atView site.stable
    exact .step origin
      (fun step => ⟨⟨⟨step.live safe pubAt,fun c =>
        SlotModel.SysTransition.readsMemory step site (fun _ _ _ => priv c _)⟩,
        fun p v mem => by
          obtain ⟨_,issued,_⟩ := step.bus
          rw [issued.log] at mem
          exact st _ p v mem⟩,step.tame t⟩)
      eq g (fun sample _ => ih sample)

def ACursor (C : Prop) (D : Addr → Prop) (J : Addr → UInt8 → Prop) (K : Addr → Prop)
    (w : InitialWorld) (e : PlatformEnv) (start : PlatformState) (I : Resume.Post)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n i b => Ready w e b ∧ KernelState b ∧ Kept start b ∧ DataKept start b ∧ I i b ∧
    ∃ x, ATrackTP w C K D J n x Q ∧ Direct.HighCert.Matches D x (view b) ∧
      Frame (Resume.StableByte w) x.ram b.cpu.external

theorem ATrackTP.follow {I : Resume.Post} {i : Nat} {b : PlatformState}
    (proof : ATrackTP w C K D J n x Q) (safe : Protects w J)
    (handler : KernelHandler w e sig) (ready : Ready w e b) (state : KernelState b)
    (same : Direct.HighCert.Matches D x (view b))
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (policy : Policy e sig (Trace D J w e sig) D I) (inv : I i b)
    (pause : ∀ {k a c o}, KernelPauseStep w e sig k a c o → StoresAvoid K e sig k a) :
    Resume.PlanCost e sig
      (NanoTime.Sys.WithControl (KernelCode.Checked D J w e sig (TameCheck C K w e sig))) n i b
      (fun j c => I j c ∧ KernelResult D w e b Q c) := by
  have start : ACursor C D J K w e b I Q n i b := ⟨ready,state,.refl _,.refl _,inv,x,proof,same,fr⟩
  refine .segment (Inv := ACursor C D J K w e b I Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start ?_ ?_ id (fun step => step)
    (fun done => done) ?_
  · intro m k a cur more blocked
    obtain ⟨h,sa,prior,data,ia,y,code,hy,fy⟩ := cur
    obtain ⟨q,rfl⟩ : ∃ q, m = q+1 := ⟨m-1,by omega⟩
    have cur' : KernelCode.Cursor D J w e sig (TameCheck C K w e sig) b I
        (fun z => ATrackTP w C K D J q z Q) 1 k a :=
      ⟨h,sa,prior,data,ia,y,code.cut.code safe,hy,fy⟩
    have text := NanoTime.Sys.cursorText cur' (by decide)
    obtain ⟨m',c,o,mv,edge,chk,⟨post,sc,prior',data',inv',z,last,hz,fz⟩,carry⟩ :=
      KernelCode.normal policy cur' (by decide) blocked
    obtain rfl : m' = 0 := by omega
    cases last with
    | done fin =>
      exact ⟨q,c,o,rfl,edge,⟨chk,⟨fun _ => text,h.masked⟩⟩,
        ⟨post,sc,prior',data',inv',z,fin,hz,fz⟩,carry⟩
  · intro m k a cur more go
    obtain ⟨h,sa,prior,data,ia,y,code,hy,fy⟩ := cur
    obtain ⟨q,rfl⟩ : ∃ q, m = q+1 := ⟨m-1,by omega⟩
    have cur' : KernelCode.Cursor D J w e sig (TameCheck C K w e sig) b I
        (fun z => ATrackTP w C K D J q z Q) 1 k a :=
      ⟨h,sa,prior,data,ia,y,code.cut.code safe,hy,fy⟩
    have text := NanoTime.Sys.cursorText cur' (by decide)
    have skipA : Kernel.Proofs.Registry.PC.skip a := fun eq => code.headSkip (hy.pc.symm.trans eq)
    obtain ⟨d,c,o,r,p⟩ := handler h.toReady sa.segments text go
    obtain ⟨post,kept,inv',res⟩ := KernelCode.resume p h policy ia
    have skipD : Kernel.Proofs.Registry.PC.skip d := by
      intro eq
      rw [p.trip.delivery.rip] at eq
      exact absurd eq (by decide)
    have en : KernelPauseStep w e sig k a d o := ⟨.enter h sa.segments (phase p),.enter p⟩
    have lv : KernelPauseStep w e sig (k+1) d c r := ⟨.leave h sa.segments (phase p),.leave p⟩
    exact ⟨_,c,p.trip.detour
        ⟨⟨.pause en,TameCheck.pause en (pause en) skipA⟩,⟨fun _ => text,h.masked⟩⟩
        ⟨⟨.pause lv,TameCheck.pause lv (pause lv) skipD⟩,NanoTime.Sys.pauseLeaveControl p⟩,
      ⟨post,p.kernel sa,prior.trans kept,data.trans p.data,inv',y,code,hy.trans res,
        fy.trans p.trip.restore.frame⟩,p.consumes⟩
  · rintro _ _ _ rfl ⟨post,sc,kept,data,inv',y,fin,rel,frame⟩
    cases fin with
    | done result => exact ⟨inv',post,sc,kept,data,y,result,rel,frame⟩

end Kernel.Proofs.Direct.SlotModel.HighCert
