import Kernel.Proofs.Service
import Kernel.Proofs.Words

namespace Kernel.Proofs.Direct.Service
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

openEnaInternals

def Tail (w : InitialWorld) (b : PlatformState) : Prop :=
  ramReadU32 b.cpu.external (w.nicMmioBase + BitVec.ofNat 64 Ena.Reg.acqTail) =
    0

namespace Shadow
variable {cfg : Ena.Config} {m n : Ram} {off : Nat}

def addr (cfg : Ena.Config) (off : Nat) := cfg.mmioBase + BitVec.ofNat 64 off

def atByte (cfg : Ena.Config) (off i : Nat) :=
  BitVec.ofNat 64 (cfg.mmioBase.toNat + off + i)

theorem atByte_eq (cfg : Ena.Config) (off i : Nat) :
    atByte cfg off i = addr cfg off + BitVec.ofNat 64 i := by
  unfold atByte addr
  rw [BitVec.ofNat_add,BitVec.ofNat_add,BitVec.ofNat_toNat]
  rfl

def Backed (cfg : Ena.Config) (m : Ram) (off : Nat) : Prop :=
  ∀ i, i < 4 → (peek m (atByte cfg off i)).isSome

def Contains (cfg : Ena.Config) (m : Ram) (off : Nat) (f : Nat → UInt8) : Prop :=
  ∀ i, i < 4 → peek m (atByte cfg off i) = some (f i)

def value (f : Nat → UInt8) : Nat :=
  (f 0).toNat + 256 * ((f 1).toNat + 256 * ((f 2).toNat + 256 * (f 3).toNat))

def octets (x : Nat) (i : Nat) : UInt8 := (x >>> (8 * i)).toUInt8

theorem value_octets (x : Nat) (h : x < 2^32) : value (octets x) = x := by
  unfold value octets
  simp only [Nat.shiftRight_eq_div_pow]
  change x / 1 % 256 + 256 * (x / 256 % 256 + 256 *
     (x / 65536 % 256 + 256 * (x / 16777216 % 256))) = x
  omega

theorem pack (f : Nat → UInt8) : word4 f 0 = (value f).toUInt32 := by
  have widen (x : UInt8) : BitVec.ofNat 32 x.toNat = x.toBitVec.setWidth 32 := by
    change BitVec.ofNat 32 x.toBitVec.toNat = _
    rw [BitVec.ofNat_toNat]
  apply UInt32.toBitVec_inj.mp
  unfold word4 value
  change _ = (UInt32.ofNat _).toBitVec
  simp only [UInt32.toBitVec_or,UInt32.toBitVec_shiftLeft,UInt8.toBitVec_toUInt32,
    UInt32.toBitVec_ofNat,UInt32.toBitVec_ofNat',BitVec.ofNat_add,BitVec.ofNat_mul,widen]
  bv_kernel

variable {f : Nat → UInt8}

theorem Contains.decoded (h : Contains cfg m off f) :
    regWord cfg m off 4 = value f := by
  have byte (i : Nat) (hi : i < 4) :
      m[BitVec.ofNat 64 (cfg.mmioBase.toNat + off + i)]? = some (f i) := h i hi
  simp only [regWord,readBytes, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,bind_pure]
  rw [show List.range' 0 4 1 = [0,1,2,3] from rfl]
  simp only [List.forIn_cons,List.forIn_nil,byte 0 (by decide),byte 1 (by decide),
    byte 2 (by decide),byte 3 (by decide)]
  rfl

theorem Contains.cpu (h : Contains cfg m off f) :
    ramReadU32 m (addr cfg off) = (value f).toUInt32 := by
  have byte (i : Nat) (hi : i < 4) :
      ramReadByte m (addr cfg off + BitVec.ofNat 64 i) = f i := by
    rw [← atByte_eq]
    change (peek _ _).getD 0 = _
    rw [h i hi]
    rfl
  have b₀ := byte 0 (by decide)
  rw [show addr cfg off + BitVec.ofNat 64 0 = addr cfg off from BitVec.add_zero _] at b₀
  have b₁ : ramReadByte m (addr cfg off + 1) = f 1 := byte 1 (by decide)
  have b₂ : ramReadByte m (addr cfg off + 2) = f 2 := byte 2 (by decide)
  have b₃ : ramReadByte m (addr cfg off + 3) = f 3 := byte 3 (by decide)
  rw [← pack,ramReadU32,b₀,b₁,b₂,b₃]
  rfl

def Coherent (cfg : Ena.Config) (m : Ram) (off : Nat) : Prop :=
  ramReadU32 m (addr cfg off) = (regWord cfg m off 4).toUInt32

theorem Contains.coherent (h : Contains cfg m off f) : Coherent cfg m off := by
  rw [Coherent,h.decoded,h.cpu]

theorem Backed.coherent (h : Backed cfg m off) : Coherent cfg m off := by
  let f := fun i => (peek m (atByte cfg off i)).getD 0
  have hs : Contains cfg m off f := by
    intro i hi
    have p := h i hi
    unfold f
    cases heq : peek m (atByte cfg off i) <;> simp [heq] at p ⊢
  exact hs.coherent

def Same (cfg : Ena.Config) (m n : Ram) (off : Nat) : Prop :=
  ∀ i, i < 4 → peek n (atByte cfg off i) = peek m (atByte cfg off i)

theorem in_bar (cfg : Ena.Config) (hi : off + 4 ≤ barSize) (i : Nat) (h : i < 4) :
    cfg.bar0Range.contains (atByte cfg off i) := by
  unfold atByte
  rw [Nat.add_assoc]
  exact bar_inside cfg (by omega)

theorem same_of_full (h : Frame cfg.bar0Range.contains m n)
    (hi : off + 4 ≤ barSize) : Same cfg m n off :=
  fun i lt => h _ (in_bar _ hi i lt)

theorem Same.read (h : Same cfg m n off) :
    readBytes n (cfg.mmioBase.toNat + off) 4 = readBytes m (cfg.mmioBase.toNat + off) 4 :=
  read_agree h

theorem Same.reg (h : Same cfg m n off) :
    regWord cfg n off 4 = regWord cfg m off 4 := by
  rw [regWord,regWord,h.read]

theorem Same.cap (h : Same cfg m n off) : capture cfg n off = capture cfg m off := by
  rw [capture,capture,h.read]

theorem Same.cpu (h : Same cfg m n off) :
    ramReadU32 n (addr cfg off) = ramReadU32 m (addr cfg off) := by
  have byte (i : Nat) (hi : i < 4) :
      ramReadByte n (addr cfg off + BitVec.ofNat 64 i) =
        ramReadByte m (addr cfg off + BitVec.ofNat 64 i) := by
    rw [← atByte_eq]
    change (peek _ _).getD 0 = (peek _ _).getD 0
    rw [h i hi]
  have b₀ := byte 0 (by decide)
  rw [show addr cfg off + BitVec.ofNat 64 0 = addr cfg off from BitVec.add_zero _] at b₀
  let b (i : Addr) := ramReadByte m (addr cfg off + i)
  have b₁ : ramReadByte n (addr cfg off + 1) = b 1 := byte 1 (by decide)
  have b₂ : ramReadByte n (addr cfg off + 2) = b 2 := byte 2 (by decide)
  have b₃ : ramReadByte n (addr cfg off + 3) = b 3 := byte 3 (by decide)
  rw [ramReadU32,ramReadU32,b₀,b₁,b₂,b₃]

theorem Coherent.frame (h : Coherent cfg m off) (f : Same cfg m n off) : Coherent cfg n off := by
  rw [Coherent,f.reg,f.cpu]
  exact h

variable {m₀ : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m₀} {k v : Nat}

private theorem fill (s : Kernel.Proofs.Checked.Ena.Step cfg m₀) (a len : Nat) (f : Nat → UInt8)
    (hw : ∀ i, i < len → cfg.deviceWritable (BitVec.ofNat 64 (a+i))) :
    let out := (List.range len).foldl (fun t i => putByte t (a+i) (f i)) s
    out.nic = s.nic ∧ out.ram = put s.ram a len f := by
  induction len with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun i hi => hw i (Nat.lt_succ_of_lt hi))
    dsimp only
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,put_succ]
    unfold putByte
    rw [dite_eq_left (hw n (Nat.lt_succ_self n))]
    exact ⟨h₁,congrArg (fun r : Ram => r.insert (BitVec.ofNat 64 (a+n)) (f n)) h₂⟩

theorem write (s : Kernel.Proofs.Checked.Ena.Step cfg m₀) (hi : off + 4 ≤ barSize) (v : Nat) :
    (setReg s off v).nic = s.nic ∧
    (setReg s off v).ram = put s.ram (cfg.mmioBase.toNat + off) 4 (octets v) :=
  fill s _ _ _ (fun i lt => by rw [Nat.add_assoc]; exact bar_write _ (by omega))

theorem written (s : Kernel.Proofs.Checked.Ena.Step cfg m₀) (hi : off + 4 ≤ barSize) (v : Nat) :
    Contains cfg (setReg s off v).ram off (octets v) := by
  intro i lt
  have hb := bar_bound cfg
  rw [(write s hi v).2,peek_put _ _ _ _ _ (by omega),atByte,addr_nat (by omega),
    ite_eq_left (by omega),Nat.add_sub_cancel_left]

theorem current (s : Kernel.Proofs.Checked.Ena.Step cfg m₀) (hi : off + 4 ≤ barSize) (hv : v < 2^32) :
    regWord cfg (setReg s off v).ram off 4 = v := by
  rw [(written s hi v).decoded,value_octets v hv]

theorem untouched (s : Kernel.Proofs.Checked.Ena.Step cfg m₀) (hi : off + 4 ≤ barSize) (v : Nat)
    (hk : k + 4 ≤ barSize) (hd : off + 4 ≤ k ∨ k + 4 ≤ off) :
    Same cfg s.ram (setReg s off v).ram k := by
  intro i lt
  have hb := bar_bound cfg
  rw [(write s hi v).2,peek_put _ _ _ _ _ (by omega),atByte,addr_nat (by omega),
    ite_eq_right (by omega)]

def tailRange (cfg : Ena.Config) : PhysRange := ⟨addr cfg Reg.acqTail, 4⟩

def Rest (cfg : Ena.Config) (p : Addr) : Prop :=
  cfg.bar0Range.contains p ∧ ¬ (tailRange cfg).contains p

theorem in_tail (cfg : Ena.Config) (p : Addr) :
    (tailRange cfg).contains p ↔ cfg.mmioBase.toNat + Reg.acqTail ≤ p.toNat ∧
      p.toNat < cfg.mmioBase.toNat + Reg.acqTail + 4 := by
  unfold tailRange addr PhysRange.contains
  rw [bar_base]
  rfl

theorem tail_write (s : Kernel.Proofs.Checked.Ena.Step cfg m₀) (v : Nat) :
    Frame (Rest cfg) s.ram (setReg s Reg.acqTail v).ram := by
  have ht : Reg.acqTail + 4 ≤ barSize := by decide
  rw [(write s ht v).2]
  have hb := bar_bound cfg
  apply Frame.block _ _ _ _ (by omega)
  intro p hp
  have h := hp.2
  rw [in_tail] at h
  omega

theorem same_of_rest (h : Frame (Rest cfg) m n)
    (hi : off + 4 ≤ barSize) (hd : off + 4 ≤ Reg.acqTail ∨ Reg.acqTail + 4 ≤ off) :
    Same cfg m n off := by
  intro i lt
  apply h _ ⟨in_bar _ hi i lt,?_⟩
  have hb := bar_bound cfg
  rw [in_tail,atByte,addr_nat (by omega)]
  omega

def Safe (cfg : Ena.Config) (_d : Ena.Device) (m : Ram) : Prop :=
  regWord cfg m Reg.acqTail 4 = 0 → Coherent cfg m Reg.acqTail

theorem Coherent.safe {d : Ena.Device} (h : Coherent cfg m Reg.acqTail) :
    Safe cfg d m := fun _ => h

theorem Safe.frame {d d' : Ena.Device} (h : Safe cfg d m)
    (f : Same cfg m n Reg.acqTail) (_head : d'.adminHead = d.adminHead) : Safe cfg d' n := by
  intro r
  rw [f.reg] at r
  exact (h r).frame f

theorem ver_cur (s : Kernel.Proofs.Checked.Ena.Step cfg m₀) :
    regCurrent s Reg.ver = true ↔ regWord cfg s.ram Reg.ver 4 = cfg.ver := by
  change (regWord cfg s.ram Reg.ver 4 == cfg.ver) = true ↔ _
  exact beq_iff_eq

theorem ctrlVer_cur (s : Kernel.Proofs.Checked.Ena.Step cfg m₀) :
    regCurrent s Reg.ctrlVer = true ↔ regWord cfg s.ram Reg.ctrlVer 4 = cfg.ctrlVer := by
  change (regWord cfg s.ram Reg.ctrlVer 4 == cfg.ctrlVer) = true ↔ _
  exact beq_iff_eq

theorem caps_cur (s : Kernel.Proofs.Checked.Ena.Step cfg m₀) :
    regCurrent s Reg.caps = true ↔ regWord cfg s.ram Reg.caps 4 = cfg.caps := by
  change (regWord cfg s.ram Reg.caps 4 == cfg.caps) = true ↔ _
  exact beq_iff_eq

theorem status_cur (s : Kernel.Proofs.Checked.Ena.Step cfg m₀) :
    regCurrent s Reg.devSts = true ↔ regWord cfg s.ram Reg.devSts 4 = status s.nic := by
  change (regWord cfg s.ram Reg.devSts 4 == status s.nic) = true ↔ _
  exact beq_iff_eq

theorem tail_cur (s : Kernel.Proofs.Checked.Ena.Step cfg m₀) :
    regCurrent s Reg.acqTail = true ↔
      regWord cfg s.ram Reg.acqTail 4 = 0 := by
  change (regWord cfg s.ram Reg.acqTail 4 == 0) = true ↔ _
  exact beq_iff_eq

theorem safe_iff (cfg : Ena.Config) (d : Ena.Device) (m : Ram) : Safe cfg d m ↔
    (regCurrent (beginStep cfg d m) Reg.acqTail = true →
     ramReadU32 m (addr cfg Reg.acqTail) = 0) := by
  rw [tail_cur]
  change _ ↔ regWord cfg m Reg.acqTail 4 = 0 → _
  constructor
  · intro h e
    exact (h e).trans (congrArg Nat.toUInt32 e)
  · intro h e
    rw [Coherent,e]
    exact h e

end Shadow

end Kernel.Proofs.Direct.Service
