import Kernel.Proofs.FamilyVectorIOPlanLoop

namespace Kernel.Proofs.Direct.SlotModel.VectorIO
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {i : Fin 16} {t ret : Addr} {j : Nat} {x : View} {a : PlatformState}

theorem notPrivate {q : Addr} (hq : q.toNat < 2^32) :
    ¬ Kernel.Spec.PageTable.privatePage.contains q := by
  have : 2^32 ≤ Kernel.Spec.PageTable.privatePage.base.toNat := by decide +kernel
  unfold PhysRange.contains
  omega

structure Copied (w : InitialWorld) (i : Fin 16) (t ret : Addr) (x v : View) : Prop where
  pc : v.pc = 0x2028ff
  sp : v.regs[4] = t+64
  bx : v.regs[3] = x.regs[1]
  bp : v.regs[5] = t+368
  r15 : v.regs[15] = x.regs[7]
  words : UserCopy.Words (t+328) ret x v.ram
  fd : memLoad v.ram (t+320) 64 = x.regs[6]
  unt : Frame (Untouched t) x.ram v.ram
  ctx : SysRead.Resident v.ram i
  tables : Direct.FsRun.RuntimeTables w v.ram
  pool : Direct.HighCopy.PoolBacked v.ram

theorem startTrack (hw : valid w) (h : Caller t ret x) (env : Env i t x)
    (small : x.regs[1].toNat ≤ 16) :
    ∃ n, 0 < n ∧ ∀ {C : Prop} {J : Addr → UInt8 → Prop}, (C → i ≠ 0) →
      HighCert.ATrackTP w C SysTransition.ParkKeep (fun _ => False) J n x (fun z => ∃ y,
        AtCopy t x y ∧
        Direct.UserCopy.Bulk.Result false i x.regs[2] (t+64) (x.regs[1] <<< 4) (t-16) 0x2028ff y z) := by
  obtain ⟨n,copy⟩ := copyPublic hw h env small
  have lo := env.lo
  have hi := env.hi
  refine ⟨17+n,by omega,fun Ci => ?_⟩
  refine HighCert.ATrackTP.bind (HighCert.ATrackTP.ofStack (toCopyK h (by omega) (by omega) small)
    SysTransition.park_kstack) fun y at₀ => ?_
  have len := shiftLen small
  have b64 : (t+64).toNat = t.toNat+64 := addr_sum _ 64 (by omega)
  refine (copy at₀ Ci fun _ k hk => notPrivate ?_).weaken fun z r => ⟨y,at₀,r⟩
  rw [show bump k = BitVec.ofNat 64 k from rfl,addr_sum _ _ (by omega),b64]
  omega

end Kernel.Proofs.Direct.SlotModel.VectorIO
