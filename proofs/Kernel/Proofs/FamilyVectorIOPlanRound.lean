import Kernel.Proofs.FamilyVectorIOPlanExit
import Kernel.Proofs.FamilyVectorIOPlanSeg

namespace Kernel.Proofs.Direct.SlotModel.VectorIO
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {i : Fin 16} {t ret acc : Addr} {k n j : Nat} {x y z : View} {a c d : PlatformState}

theorem stackInput {q : Addr} (lo : 0x1220000 ≤ q.toNat) (hi : q.toNat < 0x1240000) : Inputs q :=
  .inl (.inr (.inl ⟨lo,hi⟩))

theorem layoutIn {q : Addr} (hq : Direct.UserMap.layoutArea q) : Inputs q := by
  unfold Direct.UserMap.layoutArea Window at hq
  exact .inr (.inr (.inl ⟨by omega,by omega⟩))

theorem pagesIn {q : Addr} (hq : SlotInit.pages i q) : Inputs q := by
  have := BootPT.slot_bounds i
  unfold SlotInit.pages Window at hq
  exact .inr (.inr (.inr (.inl ⟨by omega,by omega⟩)))

theorem residentMove {m m' : Ram} {P : Addr → Prop} (r : SysRead.Resident m i) (fr : Frame P m m')
    (hl : ∀ q, Direct.UserMap.layoutArea q → P q) (hp : ∀ q, SlotInit.pages i q → P q)
    (keep : Direct.HighCert.Backing m m') : SysRead.Resident m' i :=
  ⟨r.layout.frame (fr.mono hl),r.tree.frame (fr.mono hp),
    fun p h => keep p (r.backed p h),fun p h => keep p (r.present p h)⟩

theorem layoutLow {q : Addr} (hq : Direct.UserMap.layoutArea q) : q.toNat < 0x20d1a0 := by
  unfold Direct.UserMap.layoutArea Window at hq
  omega

theorem pagesHigh {q : Addr} (hq : SlotInit.pages i q) : 0x1c10000 ≤ q.toNat := by
  have := BootPT.slot_bounds i
  unfold SlotInit.pages Window at hq
  omega

theorem recordsLow {q : Addr} (hq : Direct.FsRun.Records q) : q.toNat < 0x629300 := by
  unfold Direct.FsRun.Records at hq
  omega

theorem storeFrame (m : Ram) (q : Addr) (v : Addr) (hq : q.toNat + 8 ≤ 2^64) :
    Frame (fun p => ¬ Window q.toNat 8 p) m (memStore m q v) :=
  Frame.afterWrite _ _ _ (Frame.refl _) (by omega) fun _ hp l u => hp ⟨l,u⟩

structure Round (w : InitialWorld) (i : Fin 16) (t ret : Addr) (x : View) (k : Nat) (acc : Addr)
    (c : View) : Prop where
  head : Head t (t+64 + bump (16*k)) c
  bx : c.regs[3] = x.regs[1] - bump k
  r12 : c.regs[12] = efault
  r13 : c.regs[13] = acc
  r15 : c.regs[15] = x.regs[7]
  lt : k < x.regs[1].toNat
  words : UserCopy.Words (t+328) ret x c.ram
  unt : Frame (Untouched t) x.ram c.ram
  fd : memLoad c.ram (t+320) 64 = x.regs[6]
  ctx : SysRead.Resident c.ram i
  tables : Direct.FsRun.RuntimeTables w c.ram
  pool : Direct.HighCopy.PoolBacked c.ram

structure Inner (w : InitialWorld) (i : Fin 16) (t : Addr) (x : View) (c d : View) : Prop where
  call : SysRead.Caller t 0x202943 d
  arg : d.regs[7] = Transport.proc KernelLinkMap.pinned i
  bx : d.regs[3] = c.regs[3]
  bp : d.regs[5] = c.regs[5]
  r12 : d.regs[12] = c.regs[12]
  r13 : d.regs[13] = c.regs[13]
  r14 : d.regs[14] = c.regs[14]
  r15 : d.regs[15] = c.regs[15]
  above : Frame (fun q => Above t q ∧ ¬ Window (t.toNat+56) 8 q) c.ram d.ram
  unt : Frame (Untouched t) x.ram d.ram
  ctx : SysRead.Resident d.ram i
  tables : Direct.FsRun.RuntimeTables w d.ram
  pool : Direct.HighCopy.PoolBacked d.ram

theorem Round.entry (r : Round w i t ret x k acc y) (small : x.regs[1].toNat ≤ 16)
    (env : 0x1220060 ≤ t.toNat ∧ t.toNat + 384 ≤ 0x123fff8) :
    Inside Workspace (t+64 + bump (16*k)) 16 := by
  have := r.lt
  have := env.1
  have := env.2
  have b64 : (t+64).toNat = t.toNat+64 := addr_sum _ 64 (by omega)
  have bq : (t+64 + bump (16*k)).toNat = t.toNat+64+16*k := by
    rw [show bump (16*k) = BitVec.ofNat 64 (16*k) from rfl,addr_sum _ _ (by omega),b64]
  refine ⟨by omega,by omega,fun p l u => ?_⟩
  unfold Workspace
  omega

structure Back (w : InitialWorld) (i : Fin 16) (t : Addr) (x : View) (c f : View) : Prop where
  pc : f.pc = 0x202943
  sp : f.regs[4] = t+64
  bx : f.regs[3] = c.regs[3]
  bp : f.regs[5] = c.regs[5]
  r12 : f.regs[12] = c.regs[12]
  r13 : f.regs[13] = c.regs[13]
  r14 : f.regs[14] = c.regs[14]
  r15 : f.regs[15] = c.regs[15]
  above : Frame (fun q => Above t q ∧ ¬ Window (t.toNat+56) 8 q) c.ram f.ram
  unt : Frame (Untouched t) x.ram f.ram
  ctx : SysRead.Resident f.ram i
  tables : Direct.FsRun.RuntimeTables w f.ram
  pool : Direct.HighCopy.PoolBacked f.ram

theorem Untouched.read {q : Addr} (hq : Untouched t q) : SysRead.untouched t q := by
  obtain ⟨_,side,low,buf,tab⟩ := hq
  refine ⟨⟨fun win => ?_,buf⟩,low,tab⟩
  unfold Window at win
  omega

end Kernel.Proofs.Direct.SlotModel.VectorIO
