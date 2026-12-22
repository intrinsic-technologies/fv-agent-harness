import Kernel.Proofs.FamilyForkTameFollow
import Kernel.Proofs.HighCertPublic

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

inductive DTrackL (w : InitialWorld) (D : Addr → Prop) (J : Addr → UInt8 → Prop) (K : Addr → Prop) :
    Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → DTrackL w D J K 0 x Q
  | step {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      Origin D J x pc op → PublicAt w D x op →
      pc ≠ KernelLinkMap.pinned.execCloexecPc → pc ≠ KernelLinkMap.pinned.rxCopyEntryPc →
      (∀ s, (op.book s).MXCSR = s.MXCSR) →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) →
      x.pc = pc → op.guard x →
      (∀ sample, DTrackL w D J K n ((op.eval x sample).apply x) Q) → DTrackL w D J K (n+1) x Q

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop} {K : Addr → Prop}
  {n m k : Nat} {x : View} {pc : Addr} {op : Form} {Q R : View → Prop}

namespace DTrackL

omit [Kernel.Proofs.NetworkConfig] in
theorem issue (site : SlotModel.Site pc op) (ip : x.pc = pc) (g : op.guard x)
    (next : ∀ sample, DTrackL w D J K n ((op.eval x sample).apply x) Q)
    (none : ∀ (y : View) s, (op.eval y s).write = .none := by intro _ _; rfl)
    (hx : pc ≠ KernelLinkMap.pinned.execCloexecPc := by decide)
    (hr : pc ≠ KernelLinkMap.pinned.rxCopyEntryPc := by decide)
    (mx : ∀ s, (op.book s).MXCSR = s.MXCSR := by intro _; rfl) :
    DTrackL w D J K (n+1) x Q :=
  let origin : Origin D J x pc op := .direct site
  .step origin ((Kernel.Proofs.Direct.HighCert.Public.direct site.stable).atView origin.stable)
    hx hr mx (fun s p v mem => by rw [none x s] at mem; exact absurd mem (List.not_mem_nil)) ip g next

omit [Kernel.Proofs.NetworkConfig] in
theorem dma (site : FlowCert.DmaSite pc op) (ip : x.pc = pc) (g : op.guard x)
    (log : ∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v)
    (st : ∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p)
    (next : ∀ sample, DTrackL w D J K n ((op.eval x sample).apply x) Q)
    (hx : pc ≠ KernelLinkMap.pinned.execCloexecPc := by decide)
    (hr : pc ≠ KernelLinkMap.pinned.rxCopyEntryPc := by decide)
    (mx : ∀ s, (op.book s).MXCSR = s.MXCSR := by intro _; rfl) :
    DTrackL w D J K (n+1) x Q :=
  let origin : Origin D J x pc op := .dma site log
  .step origin ((Kernel.Proofs.Direct.HighCert.Public.direct site.stable).atView origin.stable)
    hx hr mx st ip g next

omit [Kernel.Proofs.NetworkConfig] in
theorem bind (h : DTrackL w D J K n x Q) (next : ∀ y, Q y → DTrackL w D J K k y R) :
    DTrackL w D J K (n+k) x R := by
  induction h with
  | done h => rw [Nat.zero_add]; exact next _ h
  | step s pub hx hr mx st eq g _ ih =>
    rw [Nat.succ_add]
    exact .step s pub hx hr mx st eq g fun sample => ih sample next

omit [Kernel.Proofs.NetworkConfig] in
theorem weaken (h : DTrackL w D J K n x Q) (f : ∀ y, Q y → R y) : DTrackL w D J K n x R :=
  h.bind (k := 0) fun y hy => .done (f y hy)

omit [Kernel.Proofs.NetworkConfig] in
theorem iterate {cost limit : Nat} (I : Nat → View → Prop)
    (body : ∀ {i x}, i < limit → I i x → DTrackL w D J K cost x (I (i+1)))
    {i x} (left : Nat) (count : i + left = limit) (h : I i x) :
    DTrackL w D J K (cost * left) x (I limit) := by
  induction left generalizing i x with
  | zero =>
    have eq : i = limit := by omega
    exact .done (eq ▸ h)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (body (by omega) h).bind fun _ next => ih (by omega) next

omit [Kernel.Proofs.NetworkConfig] in
theorem atPc (eq : x.pc = pc) (p : DTrackL w D J K n ⟨pc,x.regs,x.flags,x.ram⟩ Q) :
    DTrackL w D J K n x Q := by
  rw [← eq] at p
  exact p

omit [Kernel.Proofs.NetworkConfig] in
theorem jcc {c : BitVec 4} {d : BitVec 8}
    (site : SlotModel.Site pc (Form.jcc c d)) (target fall : Addr)
    (hd : pc+2+d.signExtend 64 = target) (hf : pc+2 = fall) (low : target.toNat < 2^30)
    (ip : x.pc = pc)
    (cont : DTrackL w D J K n {x with pc := (if condHolds c (StatusFlags.ofRFLAGS x.flags) then target else fall)} Q)
    (hx : pc ≠ KernelLinkMap.pinned.execCloexecPc := by decide)
    (hr : pc ≠ KernelLinkMap.pinned.rxCopyEntryPc := by decide) :
    DTrackL w D J K (n+1) x Q := by
  refine issue site ip ?_ (fun _ => ?_) (fun _ _ => rfl) hx hr (fun _ => rfl)
  · change _ → (x.pc + 2 + d.signExtend 64).toNat < 2^30
    rw [ip,hd]; exact fun _ => low
  · change DTrackL w D J K n {x with pc := (if condHolds c (StatusFlags.ofRFLAGS x.flags) then x.pc + 2 + d.signExtend 64 else x.pc + 2)} Q
    rw [ip,hd,hf]; exact cont

omit [Kernel.Proofs.NetworkConfig] in
theorem cut (h : DTrackL w D J K (m+1) x Q) :
    DTrackL w D J K 1 x (fun z => DTrackL w D J K m z Q) := by
  cases h with
  | step s pub hx hr mx st eq g cont => exact .step s pub hx hr mx st eq g fun s => .done (cont s)

omit [Kernel.Proofs.NetworkConfig] in
theorem headSkip (h : DTrackL w D J K (m+1) x Q) : x.pc ≠ KernelLinkMap.pinned.execCloexecPc := by
  cases h with
  | step _ _ hx _ _ _ eq _ _ => rw [eq]; exact hx

omit [Kernel.Proofs.NetworkConfig] in
theorem headRx (h : DTrackL w D J K (m+1) x Q) : x.pc ≠ KernelLinkMap.pinned.rxCopyEntryPc := by
  cases h with
  | step _ _ _ hr _ _ eq _ _ => rw [eq]; exact hr

theorem code (h : DTrackL w D J K n x Q) (safe : Protects w J) :
    KernelCode D J w e sig (LoggedCheck False K w e sig) n x Q := by
  induction h with
  | done p => exact .done p
  | step origin pub hx _ mx st eq g _ ih =>
    exact .step origin
      (fun step => ⟨⟨⟨step.live safe pub,fun c => c.elim⟩,fun p v mem => by
          obtain ⟨_,issued,_⟩ := step.bus
          rw [issued.log] at mem
          exact st _ p v mem⟩,step.logged hx mx⟩)
      eq g (fun sample _ => ih sample)

end DTrackL

abbrev TickD (K D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => NanoTime.Sys.WithControl (KernelCode.Checked D J w e sig (LoggedCheck False K w e sig))
    k a c o ∧ a.cpu.RIP ≠ KernelLinkMap.pinned.rxCopyEntryPc

def DCursor (D : Addr → Prop) (J : Addr → UInt8 → Prop) (K : Addr → Prop)
    (w : InitialWorld) (e : PlatformEnv) (start : PlatformState) (I : Resume.Post)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n i b => Ready w e b ∧ KernelState b ∧ Kept start b ∧ DataKept start b ∧ I i b ∧
    ∃ x, DTrackL w D J K n x Q ∧ Direct.HighCert.Matches D x (view b) ∧
      Frame (Resume.StableByte w) x.ram b.cpu.external

theorem DTrackL.follow {I : Resume.Post} {i : Nat} {b : PlatformState}
    (proof : DTrackL w D J K n x Q) (safe : Protects w J)
    (handler : KernelHandler w e sig) (ready : Ready w e b) (state : KernelState b)
    (same : Direct.HighCert.Matches D x (view b))
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (policy : Policy e sig (Trace D J w e sig) D I) (inv : I i b)
    (pause : ∀ {k a c o}, KernelPauseStep w e sig k a c o → StoresAvoid K e sig k a) :
    Resume.PlanCost e sig (TickD K D J w e sig) n i b
      (fun j c => I j c ∧ KernelResult D w e b Q c) := by
  have start : DCursor D J K w e b I Q n i b := ⟨ready,state,.refl _,.refl _,inv,x,proof,same,fr⟩
  refine .segment (Inv := DCursor D J K w e b I Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start ?_ ?_ id (fun step => step)
    (fun done => done) ?_
  · intro m k a cur more blocked
    obtain ⟨h,sa,prior,data,ia,y,code,hy,fy⟩ := cur
    obtain ⟨q,rfl⟩ : ∃ q, m = q+1 := ⟨m-1,by omega⟩
    have rxA : a.cpu.RIP ≠ KernelLinkMap.pinned.rxCopyEntryPc :=
      fun eq => code.headRx (hy.pc.symm.trans eq)
    have cur' : KernelCode.Cursor D J w e sig (LoggedCheck False K w e sig) b I
        (fun z => DTrackL w D J K q z Q) 1 k a :=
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
    have rxA : a.cpu.RIP ≠ KernelLinkMap.pinned.rxCopyEntryPc :=
      fun eq => code.headRx (hy.pc.symm.trans eq)
    have cur' : KernelCode.Cursor D J w e sig (LoggedCheck False K w e sig) b I
        (fun z => DTrackL w D J K q z Q) 1 k a :=
      ⟨h,sa,prior,data,ia,y,code.cut.code safe,hy,fy⟩
    have text := NanoTime.Sys.cursorText cur' (by decide)
    have skipA : Kernel.Proofs.Registry.PC.skip a := fun eq => code.headSkip (hy.pc.symm.trans eq)
    obtain ⟨d,c,o,r,p⟩ := handler h.toReady sa.segments text go
    obtain ⟨post,kept,inv',res⟩ := KernelCode.resume p h policy ia
    have skipD : Kernel.Proofs.Registry.PC.skip d := by
      intro eq
      rw [p.trip.delivery.rip] at eq
      exact absurd eq (by decide)
    have rxD : d.cpu.RIP ≠ KernelLinkMap.pinned.rxCopyEntryPc := by
      rw [p.trip.delivery.rip]
      decide
    have en : KernelPauseStep w e sig k a d o := ⟨.enter h sa.segments (phase p),.enter p⟩
    have lv : KernelPauseStep w e sig (k+1) d c r := ⟨.leave h sa.segments (phase p),.leave p⟩
    exact ⟨_,c,p.trip.detour
        ⟨⟨⟨.pause en,LoggedCheck.pause en (pause en) skipA⟩,⟨fun _ => text,h.masked⟩⟩,rxA⟩
        ⟨⟨⟨.pause lv,LoggedCheck.pause lv (pause lv) skipD⟩,NanoTime.Sys.pauseLeaveControl p⟩,rxD⟩,
      ⟨post,p.kernel sa,prior.trans kept,data.trans p.data,inv',y,code,hy.trans res,
        fy.trans p.trip.restore.frame⟩,p.consumes⟩
  · rintro _ _ _ rfl ⟨post,sc,kept,data,inv',y,fin,rel,frame⟩
    cases fin with
    | done result => exact ⟨inv',post,sc,kept,data,y,result,rel,frame⟩

end Kernel.Proofs.Direct.SlotModel.HighCert
