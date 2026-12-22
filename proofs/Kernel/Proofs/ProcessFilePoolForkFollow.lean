import Kernel.Proofs.ProcessFilePoolForkTrack
import Kernel.Proofs.FamilyForkTameTracked

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert.PoolFork
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessFilePool (Headers)
open Kernel.Proofs.Direct.ProcessFilePool.Fork (Scope Growth Room)
local notation "ChildPath" => Kernel.Proofs.Direct.ProcessFilePool.Fork.Cert
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop} {K : Addr → Prop}
  {child : Fin 16} {n m : Nat} {x : View} {Q : View → Prop}

def KeepsFile (a b : PlatformState) : Prop :=
  ∀ {fd o u}, ProcessView.Files.File a 1 fd o u → ProcessView.Files.File b 1 fd o u

omit [Kernel.Proofs.NetworkConfig] in
theorem protect {a b : PlatformState} (room : Room a.cpu.external (n+1))
    (fr : Frame Inputs a.cpu.external b.cpu.external) :
    KeepsFile a b ∧ Room b.cpu.external (n+1) := by
  have covered : Frame Headers a.cpu.external b.cpu.external :=
    fr.mono fun _ h => Registry.PC.Journal.kept_input (.inr (Headers.files h))
  refine ⟨fun h => (Growth.ofHeaders covered).file room h,?_⟩
  intro j
  rw [Headers.same covered j]
  exact room j

omit [Kernel.Proofs.NetworkConfig] in
theorem cut (code : ChildPath child (m+1) x Q) (peer : child ≠ 1)
    (sub : ∀ p, K p → Scope child p ∨ Window 0x62a9c6 6 p ∨ Window 0x62a9d8 4 p) :
    ForkTrack w C D J K 1 x (fun z => Growth x.ram z.ram ∧ ChildPath child m z Q) := by
  cases code with
  | issue site ip guard safe step cont =>
    refine .issue site.original.site ⟨site.skip,site.other⟩ site.original.stable ip guard ?_
      fun q => .done ⟨step q peer,cont q⟩
    intro q p v mem hk
    rcases sub p hk with hp | mac | flag
    · exact (safe q).2 p v mem hp
    · exact ((safe q).1 p v mem).1 mac
    · exact ((safe q).1 p v mem).2 flag

def Cursor (child : Fin 16) (D : Addr → Prop)
    (w : InitialWorld) (e : PlatformEnv) (start : PlatformState) (I : Resume.Post)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n i b => Ready w e b ∧ KernelState b ∧ Kept start b ∧ DataKept start b ∧ I i b ∧ Room b.cpu.external n ∧
    ∃ x, ChildPath child n x Q ∧ Direct.HighCert.Matches D x (view b) ∧
      Frame (Resume.StableByte w) x.ram b.cpu.external

theorem follow {I : Resume.Post} {i : Nat} {b : PlatformState}
    (proof : ChildPath child n x Q) (peer : child ≠ 1) (room : Room b.cpu.external n)
    (sub : ∀ p, K p → Scope child p ∨ Window 0x62a9c6 6 p ∨ Window 0x62a9d8 4 p) (safe : Protects w J)
    (handler : KernelHandler w e sig) (ready : Ready w e b) (state : KernelState b)
    (same : Direct.HighCert.Matches D x (view b))
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (policy : Policy e sig (Trace D J w e sig) D I) (inv : I i b)
    (pause : ∀ {k a c o}, KernelPauseStep w e sig k a c o → StoresAvoid K e sig k a) :
    Resume.PlanCost e sig
      (fun k a c o => ForkControl C e sig (KernelCode.Checked D J w e sig (LoggedCheck C K w e sig))
        k a c o ∧ KeepsFile a c) n i b
      (fun j c => I j c ∧ KernelResult D w e b Q c) := by
  have start : Cursor child D w e b I Q n i b := ⟨ready,state,.refl _,.refl _,inv,room,x,proof,same,fr⟩
  refine .segment (Inv := Cursor child D w e b I Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start ?_ ?_ id (fun step => step)
    (fun done => done) ?_
  · intro m k a cur more blocked
    obtain ⟨h,sa,prior,data,ia,space,y,code,hy,fy⟩ := cur
    obtain ⟨q,rfl⟩ : ∃ q, m = q+1 := ⟨m-1,by omega⟩
    have first := cut (w := w) (C := C) (D := D) (J := J) code peer sub
    have cur' : KernelCode.Cursor D J w e sig (LoggedCheck C K w e sig) b I
        (fun z => Growth y.ram z.ram ∧ ChildPath child q z Q) 1 k a :=
      ⟨h,sa,prior,data,ia,y,first.one.code safe,hy,fy⟩
    have text := NanoTime.Sys.cursorText cur' (by decide)
    obtain ⟨m',c,o,mv,edge,chk,⟨post,sc,prior',data',inv',z,last,hz,fz⟩,carry⟩ :=
      KernelCode.normal policy cur' (by decide) blocked
    obtain rfl : m' = 0 := by omega
    cases last with
    | done fin =>
      have step := fin.1.matched hy.direct hz.direct
      exact ⟨q,c,o,rfl,edge,⟨⟨chk,⟨fun _ => text,h.masked⟩,fun eq => first.headOther (hy.pc.symm.trans eq),
          first.replay h hy blocked⟩,fun held => step.file space held⟩,
        ⟨post,sc,prior',data',inv',step.room space,z,fin.2,hz,fz⟩,carry⟩
  · intro m k a cur more go
    obtain ⟨h,sa,prior,data,ia,space,y,code,hy,fy⟩ := cur
    obtain ⟨q,rfl⟩ : ∃ q, m = q+1 := ⟨m-1,by omega⟩
    have first := cut (w := w) (C := C) (D := D) (J := J) code peer sub
    have cur' : KernelCode.Cursor D J w e sig (LoggedCheck C K w e sig) b I
        (fun z => Growth y.ram z.ram ∧ ChildPath child q z Q) 1 k a :=
      ⟨h,sa,prior,data,ia,y,first.one.code safe,hy,fy⟩
    have text := NanoTime.Sys.cursorText cur' (by decide)
    have skipA : Kernel.Proofs.Registry.PC.skip a := fun eq => first.one.headSkip (hy.pc.symm.trans eq)
    obtain ⟨d,c,o,r,p⟩ := handler h.toReady sa.segments text go
    obtain ⟨post,kept,inv',res⟩ := KernelCode.resume p h policy ia
    have skipD : Kernel.Proofs.Registry.PC.skip d := by
      intro eq
      rw [p.trip.delivery.rip] at eq
      exact absurd eq (by decide)
    have otherD : d.cpu.RIP ≠ KernelLinkMap.pinned.rxCopyEntryPc := by
      rw [p.trip.delivery.rip]
      decide
    have en : KernelPauseStep w e sig k a d o := ⟨.enter h sa.segments (phase p),.enter p⟩
    have lv : KernelPauseStep w e sig (k+1) d c r := ⟨.leave h sa.segments (phase p),.leave p⟩
    have enterMem := (Registry.PC.Avoid.pause (P := Inputs) (fun _ hp => hp) (.enter p)
      ⟨fun _ => text,h.masked⟩).frame
    have leaveMem := (Registry.PC.Avoid.pause (P := Inputs) (fun _ hp => hp) (.leave p)
      (Registry.PC.Journal.entered p)).frame
    obtain ⟨inFile,inRoom⟩ := protect (a := a) (b := d) space enterMem
    obtain ⟨outFile,outRoom⟩ := protect (a := d) (b := c) inRoom leaveMem
    exact ⟨_,c,p.trip.detour
        ⟨⟨⟨.pause en,LoggedCheck.pause en (pause en) skipA⟩,⟨fun _ => text,h.masked⟩,
          fun eq => first.headOther (hy.pc.symm.trans eq),fun _ => ForkTame.Replay.pause en⟩,inFile⟩
        ⟨⟨⟨.pause lv,LoggedCheck.pause lv (pause lv) skipD⟩,NanoTime.Sys.pauseLeaveControl p,otherD,
          fun _ => ForkTame.Replay.pause lv⟩,outFile⟩,
      ⟨post,p.kernel sa,prior.trans kept,data.trans p.data,inv',outRoom,y,code,hy.trans res,
        fy.trans p.trip.restore.frame⟩,p.consumes⟩
  · rintro _ _ _ rfl ⟨post,sc,kept,data,inv',_,y,fin,rel,frame⟩
    cases fin with
    | done result => exact ⟨inv',post,sc,kept,data,y,result,rel,frame⟩

end Kernel.Proofs.Direct.SlotModel.HighCert.PoolFork
