import Kernel.Proofs.ProcessFilesTrack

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

open Kernel.Proofs.Direct.ProcessFiles.Ordinary (Cost)
private theorem fileFollow {T : Nat → View → Prop} {kc : Check}
    {I : Resume.Post} {i : Nat} {b : PlatformState} (proof : T n x)
    (first : ∀ {m y}, T (m+1) y → StackCopy.RxSiteAt y.pc y ∧ y.pc ≠ 0x200cae ∧
      y.pc ≠ KernelLinkMap.pinned.execCloexecPc ∧ KernelCode D J w e sig kc 1 y (T m))
    (last : ∀ {y}, T 0 y → Q y)
    (handler : KernelHandler w e sig) (ready : Ready w e b) (state : KernelState b)
    (same : Direct.HighCert.Matches D x (view b))
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (policy : Policy e sig (Trace D J w e sig) D I) (inv : I i b)
    (pause : ∀ {k a c o}, KernelPauseStep w e sig k a c o → Registry.PC.skip a → kc k a c o)
    :
    Cost e sig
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
        fun eq => site (hy.pc.symm.trans eq)⟩,⟨post,sc,prior',data',inv',z,rest,hz,fz⟩,carry⟩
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
    have leave : d.cpu.RIP ≠ 0x200cae := by
      rw [p.trip.delivery.rip]
      decide
    have en : KernelPauseStep w e sig k a d o := ⟨.enter h sa.segments (phase p),.enter p⟩
    have lv : KernelPauseStep w e sig (k+1) d c r := ⟨.leave h sa.segments (phase p),.leave p⟩
    exact ⟨_,c,p.trip.detour
        ⟨⟨⟨⟨.pause en,pause en skipA⟩,⟨fun _ => text,h.masked⟩⟩,rxEdge_of_site hy rx⟩,
          fun eq => site (hy.pc.symm.trans eq)⟩
        ⟨⟨⟨⟨.pause lv,pause lv skipD⟩,NanoTime.Sys.pauseLeaveControl p⟩,.inl rxD⟩,leave⟩,
      ⟨post,p.kernel sa,prior.trans kept,data.trans p.data,inv',y,code,hy.trans res,
        fy.trans p.trip.restore.frame⟩,p.consumes⟩
  · rintro _ _ _ rfl ⟨post,sc,kept,data,inv',y,fin,rel,frame⟩
    exact ⟨inv',post,sc,kept,data,y,last fin,rel,frame⟩

theorem FileTrack.follow {I : Resume.Post} {i : Nat} {b : PlatformState}
    (proof : FileTrack P w C K D J n x Q) (safe : Protects w J)
    (handler : KernelHandler w e sig) (ready : Ready w e b) (state : KernelState b)
    (same : Direct.HighCert.Matches D x (view b))
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (policy : Policy e sig (Trace D J w e sig) D I) (inv : I i b)
    (pause : ∀ {k a c o}, KernelPauseStep w e sig k a c o → StoresAvoid K e sig k a)
    :
    Cost e sig
      (WithRx (NanoTime.Sys.WithControl (KernelCode.Checked D J w e sig (TameCheckS C K D J w e sig))))
      n i b (fun j c => I j c ∧ KernelResult D w e b Q c) := by
  refine fileFollow (T := fun n y => FileTrack P w C K D J n y Q) proof ?_ ?_
    handler ready state same fr policy inv ?_
  · intro m y h
    exact ⟨h.original.toC.headRx,h.miss,h.original.toP.headSkip,h.cut.original.code safe⟩
  · intro y h
    cases h with
    | done res => exact res
  · intro k a c o step skip
    exact ⟨TameCheck.pause step (pause step) skip,fun _ => .inr (.inr step)⟩

end Kernel.Proofs.Direct.SlotModel.HighCert
