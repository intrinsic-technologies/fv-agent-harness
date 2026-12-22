import Kernel.Proofs.UserCopyTrackFollowTrap
import Kernel.Proofs.NicAdminMacFollowSlot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (WithRx)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {test : CopyGuard.Caller.Test} {P : View → Prop} {w : InitialWorld}
  {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop} {K : Addr → Prop}
  {n m : Nat} {x : View} {Q : View → Prop}

def CopyCursor (T : Nat → View → Prop) (D : Addr → Prop) (w : InitialWorld)
    (e : PlatformEnv) (start : PlatformState) (I : Resume.Post) : Resume.Assertion Nat :=
  fun n i b => Ready w e b ∧ KernelState b ∧ Kept start b ∧ DataKept start b ∧ I i b ∧
    ∃ x, T n x ∧ Direct.HighCert.Matches D x (view b) ∧
      Frame (Resume.StableByte w) x.ram b.cpu.external

private theorem copyFollow {T : Nat → View → Prop} {kc : Check}
    {I : Resume.Post} {i : Nat} {b : PlatformState} (proof : T n x)
    (first : ∀ {m y}, T (m+1) y → StackCopy.RxSiteAt y.pc y ∧ StackCopy.CopySite P y ∧
      y.pc ≠ KernelLinkMap.pinned.execCloexecPc ∧ KernelCode D J w e sig kc 1 y (T m))
    (last : ∀ {y}, T 0 y → Q y)
    (handler : KernelHandler w e sig) (ready : Ready w e b) (state : KernelState b)
    (same : Direct.HighCert.Matches D x (view b))
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (policy : Policy e sig (Trace D J w e sig) D I) (inv : I i b)
    (pause : ∀ {k a c o}, KernelPauseStep w e sig k a c o → Registry.PC.skip a → kc k a c o)
    (interpret : StackCopy.Certifies test P KernelState w D e sig) :
    CopyGuard.Caller.PlanCost test e sig
      (WithRx (NanoTime.Sys.WithControl (KernelCode.Checked D J w e sig kc)))
      n i b (fun j c => I j c ∧ KernelResult D w e b Q c) := by
  have start : CopyCursor T D w e b I n i b := ⟨ready,state,.refl _,.refl _,inv,x,proof,same,fr⟩
  refine Resume.PlanCost.segment (Inv := CopyCursor T D w e b I) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start ?_ ?_ id (fun step => step)
    (fun done => done) ?_
  · intro m k a cur more blocked
    obtain ⟨h,sa,prior,data,ia,y,code,hy,fy⟩ := cur
    obtain ⟨q,rfl⟩ : ∃ q, m = q+1 := ⟨m-1,by omega⟩
    obtain ⟨rx,site,_,step⟩ := first code
    have cur' : KernelCode.Cursor D J w e sig kc b I (T q) 1 k a :=
      ⟨h,sa,prior,data,ia,y,step,hy,fy⟩
    have text := NanoTime.Sys.cursorText cur' (by decide)
    obtain ⟨m',c,o,mv,edge,chk,⟨post,sc,prior',data',inv',z,fin,hz,fz⟩,carry⟩ :=
      KernelCode.normal policy cur' (by decide) blocked
    obtain rfl : m' = 0 := by omega
    cases fin with
    | done rest =>
      exact ⟨q,c,o,rfl,edge,⟨⟨⟨chk,⟨fun _ => text,h.masked⟩⟩,rxEdge_of_site hy rx⟩,
        interpret.apply site h hy fy sa⟩,⟨post,sc,prior',data',inv',z,rest,hz,fz⟩,carry⟩
  · intro m k a cur more go
    obtain ⟨h,sa,prior,data,ia,y,code,hy,fy⟩ := cur
    obtain ⟨q,rfl⟩ : ∃ q, m = q+1 := ⟨m-1,by omega⟩
    obtain ⟨rx,site,skip,step⟩ := first code
    have cur' : KernelCode.Cursor D J w e sig kc b I (T q) 1 k a :=
      ⟨h,sa,prior,data,ia,y,step,hy,fy⟩
    have text := NanoTime.Sys.cursorText cur' (by decide)
    have skipA : Registry.PC.skip a := fun eq => skip (hy.pc.symm.trans eq)
    obtain ⟨d,c,o,r,p⟩ := handler h.toReady sa.segments text go
    obtain ⟨post,kept,inv',res⟩ := KernelCode.resume p h policy ia
    have skipD : Registry.PC.skip d := by
      unfold Registry.PC.skip
      rw [p.trip.delivery.rip]
      decide
    have rxD : d.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
      rw [p.trip.delivery.rip]
      decide
    have leave : test e sig (k+1) d := by
      apply interpret.other
      rw [p.trip.delivery.rip]
      decide
    have en : KernelPauseStep w e sig k a d o := ⟨.enter h sa.segments (phase p),.enter p⟩
    have lv : KernelPauseStep w e sig (k+1) d c r := ⟨.leave h sa.segments (phase p),.leave p⟩
    exact ⟨_,c,p.trip.detour
        ⟨⟨⟨⟨.pause en,pause en skipA⟩,⟨fun _ => text,h.masked⟩⟩,rxEdge_of_site hy rx⟩,
          interpret.apply site h hy fy sa⟩
        ⟨⟨⟨⟨.pause lv,pause lv skipD⟩,NanoTime.Sys.pauseLeaveControl p⟩,.inl rxD⟩,leave⟩,
      ⟨post,p.kernel sa,prior.trans kept,data.trans p.data,inv',y,code,hy.trans res,
        fy.trans p.trip.restore.frame⟩,p.consumes⟩
  · rintro _ _ _ rfl ⟨post,sc,kept,data,inv',y,fin,rel,frame⟩
    exact ⟨inv',post,sc,kept,data,y,last fin,rel,frame⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ATrackUC.cut (h : ATrackUC P w C K D J (m+1) x Q) :
    ATrackUC P w C K D J 1 x (fun z => ATrackUC P w C K D J m z Q) := by
  cases h with
  | issue site eq g st t cont => exact .issue site eq g st t fun s => .done (cont s)
  | memory site pub priv eq g log st t cont =>
    exact .memory site pub priv eq g log st t fun s => .done (cont s)

omit [Kernel.Proofs.NetworkConfig] in
theorem ATrackUC.mark (h : ATrackUC P w C K D J (m+1) x Q) :
    StackCopy.CopySite P x := by
  cases h with
  | issue _ _ _ _ t _ => exact t.2
  | memory _ _ _ _ _ _ _ t _ => exact t.2

theorem ATrackUC.follow {I : Resume.Post} {i : Nat} {b : PlatformState}
    (proof : ATrackUC P w C K D J n x Q) (safe : Protects w J)
    (handler : KernelHandler w e sig) (ready : Ready w e b) (state : KernelState b)
    (same : Direct.HighCert.Matches D x (view b))
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (policy : Policy e sig (Trace D J w e sig) D I) (inv : I i b)
    (pause : ∀ {k a c o}, KernelPauseStep w e sig k a c o → StoresAvoid K e sig k a)
    (interpret : StackCopy.Certifies test P KernelState w D e sig) :
    CopyGuard.Caller.PlanCost test e sig
      (WithRx (NanoTime.Sys.WithControl (KernelCode.Checked D J w e sig (TameCheck C K w e sig))))
      n i b (fun j c => I j c ∧ KernelResult D w e b Q c) := by
  refine copyFollow (T := fun n y => ATrackUC P w C K D J n y Q) proof ?_ ?_
    handler ready state same fr policy inv ?_ interpret
  · intro m y h
    exact ⟨h.original.headRx,h.mark,h.toP.headSkip,h.cut.toP.code safe⟩
  · intro y h
    cases h with
    | done res => exact res
  · intro k a c o step skip
    exact TameCheck.pause step (pause step) skip

omit [Kernel.Proofs.NetworkConfig] in
theorem ATrackUS.cut (h : ATrackUS P w C K D J (m+1) x Q) :
    ATrackUS P w C K D J 1 x (fun z => ATrackUS P w C K D J m z Q) := by
  cases h with
  | issue site eq g st t cont => exact .issue site eq g st t fun s => .done (cont s)
  | memory site pub slot off eq g log st t cont =>
    exact .memory site pub slot off eq g log st t fun s => .done (cont s)

theorem ATrackUS.follow {I : Resume.Post} {i : Nat} {b : PlatformState}
    (proof : ATrackUS P w C K D J n x Q) (safe : Protects w J)
    (handler : KernelHandler w e sig) (ready : Ready w e b) (state : KernelState b)
    (same : Direct.HighCert.Matches D x (view b))
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (policy : Policy e sig (Trace D J w e sig) D I) (inv : I i b)
    (pause : ∀ {k a c o}, KernelPauseStep w e sig k a c o → StoresAvoid K e sig k a)
    (interpret : StackCopy.Certifies test P KernelState w D e sig) :
    CopyGuard.Caller.PlanCost test e sig
      (WithRx (NanoTime.Sys.WithControl (KernelCode.Checked D J w e sig (TameCheckS C K D J w e sig))))
      n i b (fun j c => I j c ∧ KernelResult D w e b Q c) := by
  refine copyFollow (T := fun n y => ATrackUS P w C K D J n y Q) proof ?_ ?_
    handler ready state same fr policy inv ?_ interpret
  · intro m y h
    exact ⟨h.toC.original.headRx,h.toC.mark,h.toP.headSkip,h.cut.original.code safe⟩
  · intro y h
    cases h with
    | done res => exact res
  · intro k a c o step skip
    exact ⟨TameCheck.pause step (pause step) skip,fun _ => .inr (.inr step)⟩

end Kernel.Proofs.Direct.SlotModel.HighCert
