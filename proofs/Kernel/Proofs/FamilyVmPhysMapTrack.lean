import Kernel.Proofs.FamilyForkTameFollow
import Kernel.Proofs.NicAdminMacFollowSlot
import Kernel.Proofs.AssemblyDriverCheckedAvoid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.ForkTame (ServiceByte SlotLocal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

inductive FTrackLS (w : InitialWorld) (C : Prop) (D : Addr → Prop) (J : Addr → UInt8 → Prop)
    (K : Addr → Prop) : Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → FTrackLS w C D J K 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      SlotModel.Site pc op → pc ≠ KernelLinkMap.pinned.execCloexecPc →
      pc ≠ FsRun.lm.rxCopyEntryPc →
      (∀ s, (op.book s).MXCSR = s.MXCSR) → x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) →
      (∀ sample, FTrackLS w C D J K n ((op.eval x sample).apply x) Q) →
      FTrackLS w C D J K (n+1) x Q
  | memory {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      Site D pc op → Public w op → (C → ∀ y, SlotModel.SysTransition.PrivateLocal op y) →
      (C → ∀ y, SlotLocal op y) →
      (C → ∀ sample q v, (q,v) ∈ (op.eval x sample).write.journal → ¬ ServiceByte q) →
      pc ≠ KernelLinkMap.pinned.execCloexecPc → pc ≠ FsRun.lm.rxCopyEntryPc →
      (∀ s, (op.book s).MXCSR = s.MXCSR) →
      x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v) →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) →
      (∀ sample, FTrackLS w C D J K n ((op.eval x sample).apply x) Q) →
      FTrackLS w C D J K (n+1) x Q

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop} {K : Addr → Prop}
  {n m k : Nat} {x : View} {pc : Addr} {Q R : View → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem FTrackLS.bind (h : FTrackLS w C D J K n x Q) (next : ∀ y, Q y → FTrackLS w C D J K k y R) :
    FTrackLS w C D J K (n+k) x R := by
  induction h with
  | done p => simpa using next _ p
  | issue site skip rx mx eq g st _ ih =>
    rw [Nat.add_right_comm]
    exact .issue site skip rx mx eq g st (fun sample => ih sample next)
  | memory site pub priv slot off skip rx mx eq g log st _ ih =>
    rw [Nat.add_right_comm]
    exact .memory site pub priv slot off skip rx mx eq g log st (fun sample => ih sample next)

omit [Kernel.Proofs.NetworkConfig] in
theorem FTrackLS.weaken (h : FTrackLS w C D J K n x Q) (f : ∀ y, Q y → R y) :
    FTrackLS w C D J K n x R := by
  simpa using h.bind (k := 0) (fun y q => .done (f y q))

omit [Kernel.Proofs.NetworkConfig] in
theorem FTrackLS.atPc (eq : x.pc = pc) (p : FTrackLS w C D J K n ⟨pc,x.regs,x.flags,x.ram⟩ Q) :
    FTrackLS w C D J K n x Q := by
  rw [← eq] at p
  exact p

omit [Kernel.Proofs.NetworkConfig] in
theorem FTrackLS.recast {m : Nat} (eq : n = m) (h : FTrackLS w C D J K n x Q) :
    FTrackLS w C D J K m x Q :=
  eq ▸ h

omit [Kernel.Proofs.NetworkConfig] in
theorem FTrackLS.iterate {cost limit : Nat} (I : Nat → View → Prop)
    (body : ∀ {i x}, i < limit → I i x → FTrackLS w C D J K cost x (I (i+1)))
    {i x} (left : Nat) (count : i + left = limit) (h : I i x) :
    FTrackLS w C D J K (cost * left) x (I limit) := by
  induction left generalizing i x with
  | zero =>
    have eq : i = limit := by omega
    exact .done (eq ▸ h)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (body (by omega) h).bind fun _ next => ih (by omega) next

omit [Kernel.Proofs.NetworkConfig] in
theorem FTrackLS.cut (h : FTrackLS w C D J K (m+1) x Q) :
    FTrackLS w C D J K 1 x (fun z => FTrackLS w C D J K m z Q) := by
  cases h with
  | issue site skip rx mx eq g st cont => exact .issue site skip rx mx eq g st fun s => .done (cont s)
  | memory site pub priv slot off skip rx mx eq g log st cont =>
    exact .memory site pub priv slot off skip rx mx eq g log st fun s => .done (cont s)

omit [Kernel.Proofs.NetworkConfig] in
theorem FTrackLS.headSkip (h : FTrackLS w C D J K (m+1) x Q) :
    x.pc ≠ KernelLinkMap.pinned.execCloexecPc := by
  cases h with
  | issue _ skip _ _ eq _ _ _ => rw [eq]; exact skip
  | memory _ _ _ _ _ skip _ _ eq _ _ _ _ => rw [eq]; exact skip

omit [Kernel.Proofs.NetworkConfig] in
theorem FTrackLS.headRx (h : FTrackLS w C D J K (m+1) x Q) : x.pc ≠ FsRun.lm.rxCopyEntryPc := by
  cases h with
  | issue _ _ rx _ eq _ _ _ => rw [eq]; exact rx
  | memory _ _ _ _ _ _ rx _ eq _ _ _ _ => rw [eq]; exact rx

def LoggedCheckS (C : Prop) (K D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => LoggedCheck C K w e sig k a c o ∧ SlotEdgeK C D J w e sig k a c o

theorem LoggedCheckS.pause {i : Nat} {a c : PlatformState} {o : StepObs}
    (p : KernelPauseStep w e sig i a c o) (st : StoresAvoid K e sig i a)
    (skip : Kernel.Proofs.Registry.PC.skip a) : LoggedCheckS C K D J w e sig i a c o :=
  ⟨LoggedCheck.pause p st skip,fun _ => .inr (.inr p)⟩

theorem FTrackLS.code (h : FTrackLS w C D J K n x Q) (safe : Protects w J) :
    KernelCode D J w e sig (LoggedCheckS C K D J w e sig) n x Q := by
  induction h with
  | done p => exact .done p
  | @issue n x _ pc op s skip _ mx eq g st _ ih =>
    let origin : Origin D J x pc op := .direct s
    have pub : PublicAt w D x op :=
      (Kernel.Proofs.Direct.HighCert.Public.direct s.stable).atView origin.stable
    exact .step origin
      (fun step => ⟨⟨⟨⟨step.live safe pub,fun _ => SlotModel.SysTransition.readsDirect step s⟩,
        fun p v mem => by
          obtain ⟨_,issued,_⟩ := step.bus
          rw [issued.log] at mem
          exact st _ p v mem⟩,step.logged skip mx⟩,fun _ => .inr (.inl ⟨x,pc,op,step,s⟩)⟩)
      eq g (fun sample _ => ih sample)
  | @memory n x _ pc op site pub priv slot off skip _ mx eq g log st _ ih =>
    let origin : Origin D J x pc op := .memory site log
    have pubAt : PublicAt w D x op := pub.atView site.stable
    exact .step origin
      (fun step => ⟨⟨⟨⟨step.live safe pubAt,fun c =>
        SlotModel.SysTransition.readsMemory step site (fun _ _ _ => priv c _)⟩,
        fun p v mem => by
          obtain ⟨_,issued,_⟩ := step.bus
          rw [issued.log] at mem
          exact st _ p v mem⟩,step.logged skip mx⟩,
        fun c => .inl fun _ hb act => step.protectedStep site (slot c) (off c) hb act⟩)
      eq g (fun sample _ => ih sample)

abbrev TickS (C : Prop) (K D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => NanoTime.Sys.WithControl (KernelCode.Checked D J w e sig (LoggedCheckS C K D J w e sig))
    k a c o ∧ a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc

def LCursorS (C : Prop) (D : Addr → Prop) (J : Addr → UInt8 → Prop) (K : Addr → Prop)
    (w : InitialWorld) (e : PlatformEnv) (start : PlatformState) (I : Resume.Post)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n i b => Ready w e b ∧ KernelState b ∧ Kept start b ∧ DataKept start b ∧ I i b ∧
    ∃ x, FTrackLS w C D J K n x Q ∧ Direct.HighCert.Matches D x (view b) ∧
      Frame (Resume.StableByte w) x.ram b.cpu.external

theorem FTrackLS.follow {I : Resume.Post} {i : Nat} {b : PlatformState}
    (proof : FTrackLS w C D J K n x Q) (safe : Protects w J)
    (handler : KernelHandler w e sig) (ready : Ready w e b) (state : KernelState b)
    (same : Direct.HighCert.Matches D x (view b))
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (policy : Policy e sig (Trace D J w e sig) D I) (inv : I i b)
    (pause : ∀ {k a c o}, KernelPauseStep w e sig k a c o → StoresAvoid K e sig k a) :
    Resume.PlanCost e sig (TickS C K D J w e sig) n i b
      (fun j c => I j c ∧ KernelResult D w e b Q c) := by
  have start : LCursorS C D J K w e b I Q n i b := ⟨ready,state,.refl _,.refl _,inv,x,proof,same,fr⟩
  refine .segment (Inv := LCursorS C D J K w e b I Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start ?_ ?_ id (fun step => step)
    (fun done => done) ?_
  · intro m k a cur more blocked
    obtain ⟨h,sa,prior,data,ia,y,code,hy,fy⟩ := cur
    obtain ⟨q,rfl⟩ : ∃ q, m = q+1 := ⟨m-1,by omega⟩
    have rxA : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := fun eq => code.headRx (hy.pc.symm.trans eq)
    have cur' : KernelCode.Cursor D J w e sig (LoggedCheckS C K D J w e sig) b I
        (fun z => FTrackLS w C D J K q z Q) 1 k a :=
      ⟨h,sa,prior,data,ia,y,code.cut.code safe,hy,fy⟩
    have text := NanoTime.Sys.cursorText cur' (by decide)
    obtain ⟨m',c,o,mv,edge,chk,⟨post,sc,prior',data',inv',z,last,hz,fz⟩,carry⟩ :=
      KernelCode.normal policy cur' (by decide) blocked
    obtain rfl : m' = 0 := by omega
    cases last with
    | done fin =>
      exact ⟨q,c,o,rfl,edge,⟨⟨chk,⟨fun _ => text,h.masked⟩⟩,rxA⟩,
        ⟨post,sc,prior',data',inv',z,fin,hz,fz⟩,carry⟩
  · intro m k a cur more go
    obtain ⟨h,sa,prior,data,ia,y,code,hy,fy⟩ := cur
    obtain ⟨q,rfl⟩ : ∃ q, m = q+1 := ⟨m-1,by omega⟩
    have rxA : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := fun eq => code.headRx (hy.pc.symm.trans eq)
    have cur' : KernelCode.Cursor D J w e sig (LoggedCheckS C K D J w e sig) b I
        (fun z => FTrackLS w C D J K q z Q) 1 k a :=
      ⟨h,sa,prior,data,ia,y,code.cut.code safe,hy,fy⟩
    have text := NanoTime.Sys.cursorText cur' (by decide)
    have skipA : Kernel.Proofs.Registry.PC.skip a := fun eq => code.headSkip (hy.pc.symm.trans eq)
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
        ⟨⟨⟨.pause en,LoggedCheckS.pause en (pause en) skipA⟩,⟨fun _ => text,h.masked⟩⟩,rxA⟩
        ⟨⟨⟨.pause lv,LoggedCheckS.pause lv (pause lv) skipD⟩,NanoTime.Sys.pauseLeaveControl p⟩,rxD⟩,
      ⟨post,p.kernel sa,prior.trans kept,data.trans p.data,inv',y,code,hy.trans res,
        fy.trans p.trip.restore.frame⟩,p.consumes⟩
  · rintro _ _ _ rfl ⟨post,sc,kept,data,inv',y,fin,rel,frame⟩
    cases fin with
    | done result => exact ⟨inv',post,sc,kept,data,y,result,rel,frame⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem slotNotService {u : Fin 16} {p : Addr} (ne : u ≠ 0)
    (h : (c6iMetalLayout.slotRange u).contains p) : ¬ ServiceByte p := by
  intro hit
  have sep := (show ∀ v : Fin 16, v ≠ 0 → (c6iMetalLayout.slotBase 0).toNat +
    c6iMetalLayout.slotSize 0 ≤ (c6iMetalLayout.slotBase v).toNat from by decide) u ne
  change (c6iMetalLayout.slotBase 0).toNat ≤ p.toNat ∧
    p.toNat < (c6iMetalLayout.slotBase 0).toNat + c6iMetalLayout.slotSize 0 at hit
  change (c6iMetalLayout.slotBase u).toNat ≤ p.toNat ∧
    p.toNat < (c6iMetalLayout.slotBase u).toNat + c6iMetalLayout.slotSize u at h
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem storeImmSlot (p : Addr) (rex : UInt8) (am : AddrMode) (v : BitVec 32) (x : View)
    (off : ∀ i, i < 8 → ¬ ServiceByte (p + bump i)) :
    SlotLocal (Form.storeImm p rex am v) x := by
  intro m fr g
  change Store x.ram (x.ea am (7+am.tail.length)) p 8 at g
  exact ⟨⟨g.mapping,fun i hi => (fr _ (off i hi)) ▸ g.present i hi⟩,fun _ => rfl⟩

end Kernel.Proofs.Direct.SlotModel.HighCert
