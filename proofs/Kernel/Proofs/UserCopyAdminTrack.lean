import Kernel.Proofs.UserCopyOther
import Kernel.Proofs.SysCallAdminXTrack

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.CopyGuard (Away away_of_test)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

def AdminTrack (w : InitialWorld) (D : Addr → Prop) (J : Addr → UInt8 → Prop) (K : Addr → Prop) :
    Nat → View → (View → Prop) → Prop
  | 0, x, Q => Q x
  | n+1, x, Q => Away x.pc ∧ DTrackL w D J K 1 x (fun y => AdminTrack w D J K n y Q)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop} {K : Addr → Prop}
  {n m k : Nat} {x : View} {pc : Addr} {op : Form} {Q R : View → Prop}

namespace AdminTrack

omit [Kernel.Proofs.NetworkConfig] in
theorem done {x : View} {Q : View → Prop} (out : Q x) : AdminTrack w D J K 0 x Q := out

omit [Kernel.Proofs.NetworkConfig] in
theorem issue (site : SlotModel.Site pc op) (ip : x.pc = pc) (g : op.guard x)
    (next : ∀ sample, AdminTrack w D J K n ((op.eval x sample).apply x) Q)
    (none : ∀ (y : View) s, (op.eval y s).write = .none)
    (hx : pc ≠ KernelLinkMap.pinned.execCloexecPc)
    (hr : pc ≠ KernelLinkMap.pinned.rxCopyEntryPc)
    (mx : ∀ s, (op.book s).MXCSR = s.MXCSR)
    (check : (pc == 0x205b90 || pc == 0x208280 || pc == 0x205970 || pc == 0x205db0) = false) :
    AdminTrack w D J K (n+1) x Q :=
  ⟨by rw [ip]; exact away_of_test check,
    DTrackL.issue site ip g (fun s => .done (next s)) none hx hr mx⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem dma (site : FlowCert.DmaSite pc op) (ip : x.pc = pc) (g : op.guard x)
    (log : ∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v)
    (st : ∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p)
    (next : ∀ sample, AdminTrack w D J K n ((op.eval x sample).apply x) Q)
    (hx : pc ≠ KernelLinkMap.pinned.execCloexecPc)
    (hr : pc ≠ KernelLinkMap.pinned.rxCopyEntryPc)
    (mx : ∀ s, (op.book s).MXCSR = s.MXCSR)
    (check : (pc == 0x205b90 || pc == 0x208280 || pc == 0x205970 || pc == 0x205db0) = false) :
    AdminTrack w D J K (n+1) x Q :=
  ⟨by rw [ip]; exact away_of_test check,
    DTrackL.dma site ip g log st (fun s => .done (next s)) hx hr mx⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem jcc {c : BitVec 4} {d : BitVec 8}
    (site : SlotModel.Site pc (Form.jcc c d)) (target fall : Addr)
    (hd : pc+2+d.signExtend 64 = target) (hf : pc+2 = fall) (low : target.toNat < 2^30)
    (ip : x.pc = pc)
    (cont : AdminTrack w D J K n {x with pc := (if condHolds c (StatusFlags.ofRFLAGS x.flags) then target else fall)} Q)
    (hx : pc ≠ KernelLinkMap.pinned.execCloexecPc)
    (hr : pc ≠ KernelLinkMap.pinned.rxCopyEntryPc)
    (check : (pc == 0x205b90 || pc == 0x208280 || pc == 0x205970 || pc == 0x205db0) = false) :
    AdminTrack w D J K (n+1) x Q :=
  ⟨by rw [ip]; exact away_of_test check,
    DTrackL.jcc site target fall hd hf low ip (.done cont) hx hr⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem bind (h : AdminTrack w D J K n x Q) (next : ∀ y, Q y → AdminTrack w D J K k y R) :
    AdminTrack w D J K (n+k) x R := by
  induction n generalizing x with
  | zero => rw [Nat.zero_add]; exact next x h
  | succ n ih =>
    rw [Nat.succ_add]
    obtain ⟨pc,step⟩ := h
    exact ⟨pc,step.weaken fun _ tail => ih tail⟩

end AdminTrack

abbrev AdminTrackTick (K D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => TickD K D J w e sig k a c o ∧ Away a.cpu.RIP

def AdminTrackCursor (D : Addr → Prop) (J : Addr → UInt8 → Prop) (K : Addr → Prop)
    (w : InitialWorld) (e : PlatformEnv) (start : PlatformState) (I : Resume.Post)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n i b => Ready w e b ∧ KernelState b ∧ Kept start b ∧ DataKept start b ∧ I i b ∧
    ∃ x, AdminTrack w D J K n x Q ∧ Direct.HighCert.Matches D x (view b) ∧
      Frame (Resume.StableByte w) x.ram b.cpu.external

theorem AdminTrack.follow {I : Resume.Post} {i : Nat} {b : PlatformState}
    (proof : AdminTrack w D J K n x Q) (safe : Protects w J)
    (handler : KernelHandler w e sig) (ready : Ready w e b) (state : KernelState b)
    (same : Direct.HighCert.Matches D x (view b))
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (policy : Policy e sig (Trace D J w e sig) D I) (inv : I i b)
    (pause : ∀ {k a c o}, KernelPauseStep w e sig k a c o → StoresAvoid K e sig k a) :
    Resume.PlanCost e sig (AdminTrackTick K D J w e sig) n i b
      (fun j c => I j c ∧ KernelResult D w e b Q c) := by
  have start : AdminTrackCursor D J K w e b I Q n i b := ⟨ready,state,.refl _,.refl _,inv,x,proof,same,fr⟩
  refine .segment (Inv := AdminTrackCursor D J K w e b I Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start ?_ ?_ id (fun step => step)
    (fun done => done) ?_
  · intro m k a cur more blocked
    obtain ⟨h,sa,prior,data,ia,y,code,hy,fy⟩ := cur
    obtain ⟨q,rfl⟩ : ∃ q, m = q+1 := ⟨m-1,by omega⟩
    obtain ⟨excl,step⟩ := code
    have rxA : Away a.cpu.RIP := by
      change Away (view a).pc
      rw [hy.pc]
      exact excl
    have cur' : KernelCode.Cursor D J w e sig (LoggedCheck False K w e sig) b I
        (fun z => AdminTrack w D J K q z Q) 1 k a :=
      ⟨h,sa,prior,data,ia,y,step.code safe,hy,fy⟩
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
    obtain ⟨excl,step⟩ := code
    have rxA : Away a.cpu.RIP := by
      change Away (view a).pc
      rw [hy.pc]
      exact excl
    have cur' : KernelCode.Cursor D J w e sig (LoggedCheck False K w e sig) b I
        (fun z => AdminTrack w D J K q z Q) 1 k a :=
      ⟨h,sa,prior,data,ia,y,step.code safe,hy,fy⟩
    have text := NanoTime.Sys.cursorText cur' (by decide)
    have skipA : Kernel.Proofs.Registry.PC.skip a := fun eq => step.headSkip (hy.pc.symm.trans eq)
    obtain ⟨d,c,o,r,p⟩ := handler h.toReady sa.segments text go
    obtain ⟨post,kept,inv',res⟩ := KernelCode.resume p h policy ia
    have skipD : Kernel.Proofs.Registry.PC.skip d := by
      intro eq
      rw [p.trip.delivery.rip] at eq
      exact absurd eq (by decide)
    have rxD : Away d.cpu.RIP := by
      unfold Away
      rw [p.trip.delivery.rip]
      decide
    have en : KernelPauseStep w e sig k a d o := ⟨.enter h sa.segments (phase p),.enter p⟩
    have lv : KernelPauseStep w e sig (k+1) d c r := ⟨.leave h sa.segments (phase p),.leave p⟩
    exact ⟨_,c,p.trip.detour
        ⟨⟨⟨⟨.pause en,LoggedCheck.pause en (pause en) skipA⟩,⟨fun _ => text,h.masked⟩⟩,rxA.1⟩,rxA⟩
        ⟨⟨⟨⟨.pause lv,LoggedCheck.pause lv (pause lv) skipD⟩,NanoTime.Sys.pauseLeaveControl p⟩,rxD.1⟩,rxD⟩,
      ⟨post,p.kernel sa,prior.trans kept,data.trans p.data,inv',y,⟨excl,step⟩,hy.trans res,
        fy.trans p.trip.restore.frame⟩,p.consumes⟩
  · rintro _ _ _ rfl ⟨post,sc,kept,data,inv',y,fin,rel,frame⟩
    exact ⟨inv',post,sc,kept,data,y,fin,rel,frame⟩

end Kernel.Proofs.Direct.SlotModel.HighCert
