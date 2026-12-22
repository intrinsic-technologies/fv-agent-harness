import Kernel.Proofs.FamilyVmPhysMapSteps
import Kernel.Proofs.UserCopyNoPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.ForkTame (ServiceByte SlotLocal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

inductive FTrackLU (w : InitialWorld) (C : Prop) (D : Addr → Prop) (J : Addr → UInt8 → Prop)
    (K : Addr → Prop) : Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → FTrackLU w C D J K 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      SlotModel.Site pc op → pc ≠ KernelLinkMap.pinned.execCloexecPc →
      CopyGuard.Away pc →
      (∀ s, (op.book s).MXCSR = s.MXCSR) → x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) →
      (∀ sample, FTrackLU w C D J K n ((op.eval x sample).apply x) Q) →
      FTrackLU w C D J K (n+1) x Q
  | memory {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      Site D pc op → Public w op → (C → ∀ y, SlotModel.SysTransition.PrivateLocal op y) →
      (C → ∀ y, SlotLocal op y) →
      (C → ∀ sample q v, (q,v) ∈ (op.eval x sample).write.journal → ¬ ServiceByte q) →
      pc ≠ KernelLinkMap.pinned.execCloexecPc → CopyGuard.Away pc →
      (∀ s, (op.book s).MXCSR = s.MXCSR) →
      x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v) →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) →
      (∀ sample, FTrackLU w C D J K n ((op.eval x sample).apply x) Q) →
      FTrackLU w C D J K (n+1) x Q

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop} {K : Addr → Prop}
  {n m k : Nat} {x : View} {pc : Addr} {Q R : View → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem FTrackLU.bind (h : FTrackLU w C D J K n x Q) (next : ∀ y, Q y → FTrackLU w C D J K k y R) :
    FTrackLU w C D J K (n+k) x R := by
  induction h with
  | done p => simpa using next _ p
  | issue site skip rx mx eq g st _ ih =>
    rw [Nat.add_right_comm]
    exact .issue site skip rx mx eq g st (fun sample => ih sample next)
  | memory site pub priv slot off skip rx mx eq g log st _ ih =>
    rw [Nat.add_right_comm]
    exact .memory site pub priv slot off skip rx mx eq g log st (fun sample => ih sample next)

omit [Kernel.Proofs.NetworkConfig] in
theorem FTrackLU.weaken (h : FTrackLU w C D J K n x Q) (f : ∀ y, Q y → R y) :
    FTrackLU w C D J K n x R := by
  simpa using h.bind (k := 0) (fun y q => .done (f y q))

omit [Kernel.Proofs.NetworkConfig] in
theorem FTrackLU.atPc (eq : x.pc = pc) (p : FTrackLU w C D J K n ⟨pc,x.regs,x.flags,x.ram⟩ Q) :
    FTrackLU w C D J K n x Q := by
  rw [← eq] at p
  exact p

omit [Kernel.Proofs.NetworkConfig] in
theorem FTrackLU.recast {m : Nat} (eq : n = m) (h : FTrackLU w C D J K n x Q) :
    FTrackLU w C D J K m x Q :=
  eq ▸ h

omit [Kernel.Proofs.NetworkConfig] in
theorem FTrackLU.iterate {cost limit : Nat} (I : Nat → View → Prop)
    (body : ∀ {i x}, i < limit → I i x → FTrackLU w C D J K cost x (I (i+1)))
    {i x} (left : Nat) (count : i + left = limit) (h : I i x) :
    FTrackLU w C D J K (cost * left) x (I limit) := by
  induction left generalizing i x with
  | zero =>
    have eq : i = limit := by omega
    exact .done (eq ▸ h)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (body (by omega) h).bind fun _ next => ih (by omega) next

omit [Kernel.Proofs.NetworkConfig] in
theorem FTrackLU.cut (h : FTrackLU w C D J K (m+1) x Q) :
    FTrackLU w C D J K 1 x (fun z => FTrackLU w C D J K m z Q) := by
  cases h with
  | issue site skip rx mx eq g st cont => exact .issue site skip rx mx eq g st fun s => .done (cont s)
  | memory site pub priv slot off skip rx mx eq g log st cont =>
    exact .memory site pub priv slot off skip rx mx eq g log st fun s => .done (cont s)

omit [Kernel.Proofs.NetworkConfig] in
theorem FTrackLU.headSkip (h : FTrackLU w C D J K (m+1) x Q) :
    x.pc ≠ KernelLinkMap.pinned.execCloexecPc := by
  cases h with
  | issue _ skip _ _ eq _ _ _ => rw [eq]; exact skip
  | memory _ _ _ _ _ skip _ _ eq _ _ _ _ => rw [eq]; exact skip

omit [Kernel.Proofs.NetworkConfig] in
theorem FTrackLU.headAway (h : FTrackLU w C D J K (m+1) x Q) : CopyGuard.Away x.pc := by
  cases h with
  | issue _ _ rx _ eq _ _ _ => rw [eq]; exact rx
  | memory _ _ _ _ _ _ rx _ eq _ _ _ _ => rw [eq]; exact rx

omit [Kernel.Proofs.NetworkConfig] in
theorem FTrackLU.original (h : FTrackLU w C D J K n x Q) : FTrackLS w C D J K n x Q := by
  induction h with
  | done p => exact .done p
  | issue site skip away mx eq g st _ ih => exact .issue site skip away.1 mx eq g st ih
  | memory site pub priv slot off skip away mx eq g log st _ ih =>
    exact .memory site pub priv slot off skip away.1 mx eq g log st ih

def LCursorU (C : Prop) (D : Addr → Prop) (J : Addr → UInt8 → Prop) (K : Addr → Prop)
    (w : InitialWorld) (e : PlatformEnv) (start : PlatformState) (I : Resume.Post)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n i b => Ready w e b ∧ KernelState b ∧ Kept start b ∧ DataKept start b ∧ I i b ∧
    ∃ x, FTrackLU w C D J K n x Q ∧ Direct.HighCert.Matches D x (view b) ∧
      Frame (Resume.StableByte w) x.ram b.cpu.external

theorem FTrackLU.followAway {I : Resume.Post} {i : Nat} {b : PlatformState}
    (proof : FTrackLU w C D J K n x Q) (safe : Protects w J)
    (handler : KernelHandler w e sig) (ready : Ready w e b) (state : KernelState b)
    (same : Direct.HighCert.Matches D x (view b))
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (policy : Policy e sig (Trace D J w e sig) D I) (inv : I i b)
    (pause : ∀ {k a c o}, KernelPauseStep w e sig k a c o → StoresAvoid K e sig k a) :
    Resume.PlanCost e sig (fun k a c o => TickS C K D J w e sig k a c o ∧ CopyGuard.Away a.cpu.RIP) n i b
      (fun j c => I j c ∧ KernelResult D w e b Q c) := by
  have start : LCursorU C D J K w e b I Q n i b := ⟨ready,state,.refl _,.refl _,inv,x,proof,same,fr⟩
  refine .segment (Inv := LCursorU C D J K w e b I Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start ?_ ?_ id (fun step => step)
    (fun done => done) ?_
  · intro m k a cur more blocked
    obtain ⟨h,sa,prior,data,ia,y,code,hy,fy⟩ := cur
    obtain ⟨q,rfl⟩ : ∃ q, m = q+1 := ⟨m-1,by omega⟩
    have rxA : CopyGuard.Away a.cpu.RIP := by
      rw [show a.cpu.RIP = y.pc from hy.pc]
      exact code.headAway
    have cur' : KernelCode.Cursor D J w e sig (LoggedCheckS C K D J w e sig) b I
        (fun z => FTrackLU w C D J K q z Q) 1 k a :=
      ⟨h,sa,prior,data,ia,y,code.cut.original.code safe,hy,fy⟩
    have text := NanoTime.Sys.cursorText cur' (by decide)
    obtain ⟨m',c,o,mv,edge,chk,⟨post,sc,prior',data',inv',z,last,hz,fz⟩,carry⟩ :=
      KernelCode.normal policy cur' (by decide) blocked
    obtain rfl : m' = 0 := by omega
    cases last with
    | done fin =>
      exact ⟨q,c,o,rfl,edge,⟨⟨⟨chk,⟨fun _ => text,h.masked⟩⟩,rxA.1⟩,rxA⟩,
        ⟨post,sc,prior',data',inv',z,fin,hz,fz⟩,carry⟩
  · intro m k a cur more go
    obtain ⟨h,sa,prior,data,ia,y,code,hy,fy⟩ := cur
    obtain ⟨q,rfl⟩ : ∃ q, m = q+1 := ⟨m-1,by omega⟩
    have rxA : CopyGuard.Away a.cpu.RIP := by
      rw [show a.cpu.RIP = y.pc from hy.pc]
      exact code.headAway
    have cur' : KernelCode.Cursor D J w e sig (LoggedCheckS C K D J w e sig) b I
        (fun z => FTrackLU w C D J K q z Q) 1 k a :=
      ⟨h,sa,prior,data,ia,y,code.cut.original.code safe,hy,fy⟩
    have text := NanoTime.Sys.cursorText cur' (by decide)
    have skipA : Kernel.Proofs.Registry.PC.skip a := fun eq => code.headSkip (hy.pc.symm.trans eq)
    obtain ⟨d,c,o,r,p⟩ := handler h.toReady sa.segments text go
    obtain ⟨post,kept,inv',res⟩ := KernelCode.resume p h policy ia
    have skipD : Kernel.Proofs.Registry.PC.skip d := by
      intro eq
      rw [p.trip.delivery.rip] at eq
      exact absurd eq (by decide)
    have rxD : CopyGuard.Away d.cpu.RIP := by
      unfold CopyGuard.Away
      rw [p.trip.delivery.rip]
      decide
    have en : KernelPauseStep w e sig k a d o := ⟨.enter h sa.segments (phase p),.enter p⟩
    have lv : KernelPauseStep w e sig (k+1) d c r := ⟨.leave h sa.segments (phase p),.leave p⟩
    exact ⟨_,c,p.trip.detour
        ⟨⟨⟨⟨.pause en,LoggedCheckS.pause en (pause en) skipA⟩,⟨fun _ => text,h.masked⟩⟩,rxA.1⟩,rxA⟩
        ⟨⟨⟨⟨.pause lv,LoggedCheckS.pause lv (pause lv) skipD⟩,NanoTime.Sys.pauseLeaveControl p⟩,rxD.1⟩,rxD⟩,
      ⟨post,p.kernel sa,prior.trans kept,data.trans p.data,inv',y,code,hy.trans res,
        fy.trans p.trip.restore.frame⟩,p.consumes⟩
  · rintro _ _ _ rfl ⟨post,sc,kept,data,inv',y,fin,rel,frame⟩
    cases fin with
    | done result => exact ⟨inv',post,sc,kept,data,y,result,rel,frame⟩

theorem FTrackLU.follow {I : Resume.Post} {i : Nat} {b : PlatformState}
    (proof : FTrackLU w C D J K n x Q) (safe : Protects w J)
    (handler : KernelHandler w e sig) (ready : Ready w e b) (state : KernelState b)
    (same : Direct.HighCert.Matches D x (view b))
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (policy : Policy e sig (Trace D J w e sig) D I) (inv : I i b)
    (pause : ∀ {k a c o}, KernelPauseStep w e sig k a c o → StoresAvoid K e sig k a) :
    CopyGuard.NoPlan e sig (TickS C K D J w e sig) n i b
      (fun j c => I j c ∧ KernelResult D w e b Q c) :=
  Resume.PlanCost.map (proof.followAway safe handler ready state same fr policy inv pause)
    fun _ _ _ _ _ step => ⟨step.1,step.2.noEntry⟩

end Kernel.Proofs.Direct.SlotModel.HighCert
