import Harness.Proofs.BusPhysical
import Harness.Proofs.PipeByteOrigins
import X86Proofs.Program.ReadWrite.Store

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Pipes
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout X86Proofs
open _root_.JobChannel.Harness Harness.Spec.Runtime
open Low (Word)
variable {d e : Pipe} {j : Journal} {r : KernelRun} {k n i t : Nat} {m m' : Ram}
  {p a x : Word} {v : BitVec n}

private theorem memByte_eq_ramReadByte (m : Ram) (a : Word) :
    memByte m a = ramReadByte m a := rfl

private theorem zeroOr {w : Nat} (x : BitVec w) : (0 : BitVec w) ||| x = x := BitVec.zero_or

theorem bits (m : Ram) (a : Word) :
    (ramReadU32 m a).toNat = (memLoad m a 32).toNat := by
  unfold ramReadU32 memLoad
  rw [show 32 / 8 = 4 from rfl, show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, BitVec.add_zero,
    show (BitVec.ofNat 64 1) = (1 : Word) from rfl,
    show (BitVec.ofNat 64 2) = (2 : Word) from rfl,
    show (BitVec.ofNat 64 3) = (3 : Word) from rfl,
    memByte_eq_ramReadByte, show 8 * 0 = 0 from rfl, show 8 * 1 = 8 from rfl,
    show 8 * 2 = 16 from rfl, show 8 * 3 = 24 from rfl,
    BitVec.shiftLeft_zero, zeroOr]
  apply congrArg BitVec.toNat
  change (ramReadByte m a).toUInt32.toBitVec |||
    ((ramReadByte m (a + 1)).toUInt32.toBitVec <<< 8) |||
    ((ramReadByte m (a + 2)).toUInt32.toBitVec <<< 16) |||
    ((ramReadByte m (a + 3)).toUInt32.toBitVec <<< 24) = _
  have hu : ∀ b : UInt8, b.toUInt32.toBitVec = BitVec.ofNat 32 b.toNat := fun b => by
    apply BitVec.eq_of_toNat_eq
    have : b.toNat < 256 := b.toBitVec.isLt
    simp only [UInt32.toNat_toBitVec, UInt8.toNat_toUInt32, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [hu, hu, hu, hu]

def Below (l r : Ram) := ∀ x : Word, x.toNat < 0x1600000 → l[x]? = r[x]?

theorem Below.byte (eq : Below m m') (lt : a.toNat < 0x1600000) :
    ramReadByte m a = ramReadByte m' a :=
  congrArg (fun o : Option UInt8 => o.getD 0) (eq _ lt)

theorem word_congr (eq : ∀ i < 4, ramReadByte m (a + BitVec.ofNat 64 i) =
    ramReadByte m' (a + BitVec.ofNat 64 i)) : ramReadU32 m a = ramReadU32 m' a := by
  unfold ramReadU32
  have zero := eq 0 (by decide)
  rw [show a + BitVec.ofNat 64 0 = a by exact BitVec.add_zero _] at zero
  rw [zero,show ramReadByte m (a+1) = _ from eq 1 (by decide),
    show ramReadByte m (a+2) = _ from eq 2 (by decide),
    show ramReadByte m (a+3) = _ from eq 3 (by decide)]
  rfl

theorem small_add (lt : a.toNat + i < 0x1600000) :
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem Below.word (eq : Below m m') (lt : a.toNat + 4 ≤ 0x1600000) :
    ramReadU32 m a = ramReadU32 m' a := by
  apply word_congr
  intro i hi
  exact eq.byte (by rw [small_add (by omega)]; omega)

def After (r : KernelRun) (k : Nat) (p : Word) (v : BitVec n) :=
  Below (r.state (k+1)).cpu.external (memStore (r.state k).cpu.external p v)

theorem afterStore {root : Word} {cpu : Low.Cpu} (kernel : Kernel) (cov : r.Covered k)
    (store : Low.EffectAt r k root cpu x p v) :
    After r k p v := fun _ lt => store.after kernel cov lt

theorem After.word {w : BitVec 32} (h : After r k p w) (lt : p.toNat + 4 ≤ 0x1600000) :
    (ramReadU32 (r.state (k+1)).cpu.external p).toNat = w.toNat := by
  rw [Below.word h lt,bits,memLoad_memStore _ _ (by decide) (by decide)]

theorem After.byte {b : BitVec 8} (h : After r k p b) (lt : p.toNat < 0x1600000) :
    ramReadByte (r.state (k+1)).cpu.external p = UInt8.ofBitVec b := by
  rw [Below.byte h lt]
  have self := memStore_getElem?_self_of_le (r.state k).cpu.external p b
    (by decide) 0 (by decide)
  rw [show p + BitVec.ofNat 64 0 = p by exact BitVec.add_zero _] at self
  change ((memStore _ _ _)[p]?).getD 0 = _
  rw [self,Option.getD_some]
  exact (by decide +kernel : ∀ x : BitVec 8, storedByte x 0 = UInt8.ofBitVec x) b

end JobChannel.HTTPS.Agent.Pipes
