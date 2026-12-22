import Kernel.Proofs.ServiceOpen
import Kernel.Proofs.Device
import Kernel.Proofs.Lockstep
import Kernel.Proofs.BootImage

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Service
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 240000

variable {cfg : Ena.Config} {m n : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem bar_base (cfg : Ena.Config) : cfg.mmioBase = 0xa8000000#64 := by
  obtain ⟨lo,hi⟩ := cfg.inPciHole
  change 0xa8000000 ≤ cfg.mmioBase.toNat at lo
  change cfg.mmioBase.toNat + 8192 ≤ 0xa8002000 at hi
  apply BitVec.eq_of_toNat_eq
  change cfg.mmioBase.toNat = 0xa8000000
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem bar_bound (cfg : Ena.Config) : cfg.mmioBase.toNat + barSize ≤ 2 ^ 64 := by
  rw [bar_base]
  decide

omit [Kernel.Proofs.NetworkConfig] in
theorem bar_inside (cfg : Ena.Config) {i : Nat} (hi : i < barSize) :
    cfg.bar0Range.contains (BitVec.ofNat 64 (cfg.mmioBase.toNat + i)) := by
  have h := bar_bound cfg
  unfold Ena.Config.bar0Range PhysRange.contains
  rw [addr_nat (by omega)]
  change cfg.mmioBase.toNat ≤ cfg.mmioBase.toNat + i ∧ cfg.mmioBase.toNat + i < cfg.mmioBase.toNat + barSize
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem bar_write (cfg : Ena.Config) {i : Nat} (hi : i < barSize) :
    cfg.deviceWritable (BitVec.ofNat 64 (cfg.mmioBase.toNat + i)) :=
  .inr (bar_inside cfg hi)

section
openPhysicalEnaInternals

omit [Kernel.Proofs.NetworkConfig] in
private theorem fill (s : Kernel.Spec.Ena.Step cfg m) (a len : Nat) (v : Nat → UInt8) :
    let out := (List.range len).foldl (fun t i => putByte t (a+i) (v i)) s
    out.nic = s.nic ∧ out.ram = put s.ram a len v := by
  induction len with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := ih
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, put_succ]
    unfold putByte
    exact ⟨h₁,congrArg (fun r : Ram => r.insert (BitVec.ofNat 64 (a+n)) (v n)) h₂⟩

def Bar (cfg : Ena.Config) (m : Ram) (f : Nat → UInt8) : Prop :=
  ∀ i, i < barSize → peek m (BitVec.ofNat 64 (cfg.mmioBase.toNat+i)) = some (f i)

def overlay (f : Nat → UInt8) (off val i : Nat) : UInt8 :=
  if off ≤ i ∧ i < off + 4 then (val >>> (8 * (i - off))).toUInt8 else f i

omit [Kernel.Proofs.NetworkConfig] in
private theorem set_word (s : Kernel.Spec.Ena.Step cfg m) {f : Nat → UInt8}
    (h : s.nic = {} ∧ Bar cfg s.ram f) (off val : Nat) (hi : off + 4 ≤ barSize) :
    let out := setReg s off val
    out.nic = {} ∧ Bar cfg out.ram (overlay f off val) := by
  have bound := bar_bound cfg
  obtain ⟨hd,hr⟩ := fill s (cfg.mmioBase.toNat + off) 4 (fun i => (val >>> (8 * i)).toUInt8)
  refine ⟨hd.trans h.1, ?_⟩
  intro i h₀
  dsimp only [setReg, putField]
  rw [hr,peek_put _ _ _ _ _ (by omega),addr_nat (by omega),h.2 i h₀]
  unfold overlay
  split
  · rw [ite_eq_left (by omega),show cfg.mmioBase.toNat+i-(cfg.mmioBase.toNat+off) = i-off by omega]
  · rw [ite_eq_right (by omega)]

def resetByte : Nat → UInt8 :=
  triggers.foldl (fun f off => overlay f off sentinel.toNat)
    (overlay (overlay (overlay (overlay (fun _ => 0) Reg.ver 0xa) Reg.ctrlVer 0x01000001)
      Reg.caps 0x3028) Reg.devSts 1)

omit [Kernel.Proofs.NetworkConfig] in
private theorem blank (cfg : Ena.Config) (m : Ram) :
    let z := (List.range barSize).foldl (fun t i => putByte t (cfg.mmioBase.toNat+i) 0) (start cfg {} m)
    z.nic = {} ∧ Bar cfg z.ram (fun _ => 0) := by
  have zero := fill (start cfg {} m) cfg.mmioBase.toNat barSize (fun _ => 0)
  refine ⟨zero.1, ?_⟩
  intro i hi
  have bound := bar_bound cfg
  rw [zero.2,peek_put _ _ _ _ _ bound,addr_nat (by omega),ite_eq_left (by omega)]

def Reset (s : Kernel.Spec.Ena.Step cfg m) : Prop := s.nic = {} ∧ Bar cfg s.ram resetByte

omit [Kernel.Proofs.NetworkConfig] in
private theorem arm (z : Kernel.Spec.Ena.Step cfg m) (hz : z.nic = {} ∧ Bar cfg z.ram (fun _ => 0)) :
    let y := setReg (setReg (setReg (setReg z Reg.ver cfg.ver) Reg.ctrlVer cfg.ctrlVer)
      Reg.caps cfg.caps) Reg.devSts 1
    let out := triggers.foldl (fun t off => setReg t off sentinel.toNat) y
    Reset out := by
  unfold Reset
  have ver := set_word _ (set_word z hz Reg.ver cfg.ver (by decide)) Reg.ctrlVer cfg.ctrlVer (by decide)
  have h := set_word _ (set_word _ ver Reg.caps cfg.caps (by decide)) Reg.devSts 1 (by decide)
  exact List.foldl_rel (r := fun (s : Kernel.Spec.Ena.Step cfg m) f => s.nic = {} ∧ Bar cfg s.ram f)
    (l := triggers) (f := fun s off => setReg s off sentinel.toNat)
    (g := fun f off => overlay f off sentinel.toNat) h (by
      intro off ho s f hs
      apply set_word _ hs
      simp only [triggers,List.mem_cons,List.not_mem_nil,or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

omit [Kernel.Proofs.NetworkConfig] in
theorem initialized (cfg : Ena.Config) (m : Ram) :
    Reset (Ena.initializeBar0 cfg m) := by
  unfold Ena.initializeBar0
  exact arm _ (blank cfg m)

end

openEnaInternals

private def readStep (m : Ram) (a i : Nat) (b : ByteArray) : Option (ForInStep ByteArray) := do
  let v ← peek m (BitVec.ofNat 64 (a + i))
  return .yield (b.push v)

omit [Kernel.Proofs.NetworkConfig] in
private theorem read_list (m : Ram) (a len : Nat) :
    readBytes m a len = forIn (List.range len) (ByteArray.emptyWithCapacity len) (readStep m a) := by
  simp only [readBytes, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.range_eq_range', bind_pure]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem read_agree {a len : Nat} (h : ∀ i, i < len →
    peek m (BitVec.ofNat 64 (a+i)) = peek n (BitVec.ofNat 64 (a+i))) :
    readBytes m a len = readBytes n a len := by
  have go (xs : List Nat) (b : ByteArray) (hs : ∀ i ∈ xs, i < len) :
      forIn xs b (readStep m a) = forIn xs b (readStep n a) := by
    induction xs generalizing b with
    | nil => rfl
    | cons x xs ih =>
      rw [List.forIn_cons,List.forIn_cons]
      have eq : readStep m a x b = readStep n a x b := by
        unfold readStep
        rw [h _ (hs _ (.head _))]
      rw [eq]
      apply congrArg (Option.bind (readStep n a x b))
      funext s
      cases s with
      | done => rfl
      | yield b => exact ih b (fun i hi => hs _ (.tail _ hi))
  rw [read_list,read_list]
  exact go _ _ (fun i hi => List.mem_range.mp hi)

private def readFour (f : Nat → UInt8) (off : Nat) : ByteArray :=
  ⟨#[f off, f (off+1), f (off+2), f (off+3)]⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem read_four {f : Nat → UInt8} (bar : Bar cfg m f) {off : Nat}
    (hi : off + 4 ≤ barSize) :
    readBytes m (cfg.mmioBase.toNat + off) 4 = some (readFour f off) := by
  have step (i : Nat) (h : i < 4) (b : ByteArray) :
      readStep m (cfg.mmioBase.toNat + off) i b = some (.yield (b.push (f (off+i)))) := by
    unfold readStep
    rw [Nat.add_assoc,bar _ (by omega)]
    rfl
  rw [read_list, show List.range 4 = [0,1,2,3] from rfl]
  simp only [List.forIn_cons,List.forIn_nil,step 0 (by decide),step 1 (by decide),
    step 2 (by decide),step 3 (by decide)]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
private theorem no_capture (h : Bar cfg m resetByte) (off : Nat) (ho : off ∈ triggers) :
    capture cfg m off = none := by
  have bound : off + 4 ≤ barSize := by
    simp only [triggers,List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  unfold capture
  rw [read_four h bound]
  simp only [triggers,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem no_events (h : Bar cfg m resetByte) : barEvents cfg m = [] := by
  have aux : ∀ l : List Nat, (∀ x ∈ l, x ∈ triggers) → l.filterMap (capture cfg m) = [] := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons x xs ih =>
      intro hall
      rw [List.filterMap_cons,no_capture h x (hall x (.head _))]
      exact ih (fun y hy => hall y (.tail _ hy))
  exact aux _ (fun _ hi => hi)

omit [Kernel.Proofs.NetworkConfig] in
private theorem reset_word (h : Bar cfg m resetByte) (off : Nat) (b : off + 4 ≤ barSize) :
    regWord cfg (beginStep cfg {} m).ram off 4 = field (readFour resetByte off) 0 4 := by
  change regWord cfg m off 4 = _
  unfold regWord
  rw [read_four h b]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem versions (h : Bar cfg m resetByte) :
    let s := beginStep cfg {} m
    regCurrent s Reg.ver = true ∧ regCurrent s Reg.ctrlVer = true := by
  constructor
  · apply beq_iff_eq.mpr
    exact (reset_word h Reg.ver (by decide)).trans (show _ = 0xa from rfl)
  · apply beq_iff_eq.mpr
    exact (reset_word h Reg.ctrlVer (by decide)).trans (show _ = 0x01000001 from rfl)

omit [Kernel.Proofs.NetworkConfig] in
theorem registers (h : Bar cfg m resetByte) :
    let s := beginStep cfg {} m
    regCurrent s Reg.caps = true ∧ regCurrent s Reg.devSts = true ∧
    regCurrent s Reg.acqTail = true := by
  refine ⟨?_,?_,?_⟩ <;> unfold regCurrent <;> rw [reset_word h _ (by decide)] <;> rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem Bar.frame {f : Nat → UInt8} (hb : Bar cfg m f)
    (h : Frame cfg.bar0Range.contains m n) : Bar cfg n f :=
  fun i hi => (h _ (bar_inside _ hi)).trans (hb i hi)

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState} {u : BusCpu}

structure Cold (w : InitialWorld) (b : PlatformState) : Prop where
  mac : b.nic.cfg.mac = w.deviceMac
  bar : b.nic.cfg.mmioBase = w.nicMmioBase
  dma : b.nic.cfg.dma = c6iMetalLayout.nicDma
  idle : b.nic.dev = {}
  image : Bar b.nic.cfg b.cpu.external resetByte
  cursor : b.rxCursor = 0

omit [Kernel.Proofs.NetworkConfig] in
theorem Cold.raise (h : Cold w b) (x : Option AsyncSignal) : Cold w (raiseSignal x b) := by
  rcases x with _ | (_ | _) <;> exact ⟨h.mac,h.bar,h.dma,h.idle,h.image,h.cursor⟩

theorem installed_bar (hw : valid w) (e : PlatformEnv) (m : Ram) (cfg : Ena.Config) :
    Frame cfg.bar0Range.contains m (installed w e m) := by
  have bounds : ∀ p, cfg.bar0Range.contains p → 0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000 := by
    unfold Ena.Config.bar0Range
    rw [bar_base]
    exact fun _ hp => hp
  apply Frame.trans (m' := loaded m)
  · apply (loaded_frame _).mono
    intro p hp
    have := bounds _ hp
    unfold inText inRO inData inBSS
    omega
  · apply (install_keeps hw e _).mono
    intro p hp
    have := bounds _ hp
    unfold Kept OutPT Outside
    omega

theorem boot (hb : Booted pin w e b) : Cold w b := by
  have en := entry hb
  obtain ⟨d,hd,hn,hm⟩ := en.memory
  have id : d.nic.dev = {} ∧ Bar d.nic.cfg d.ram resetByte := by
    unfold bootNic at hd
    cases hc : enaConfigAt w.deviceMac w.nicMmioBase w.layout.nicDma with
    | none => rw [hc] at hd; contradiction
    | some cfg =>
      rw [hc,Option.map_some] at hd
      have eq := Option.some.inj hd
      have init := initialized cfg (zeroPhysRange Uart.page (handoffRam w))
      change (⟨⟨cfg,(Ena.initializeBar0 cfg (zeroPhysRange Uart.page (handoffRam w))).nic⟩,
        w.nicMmioBase,(Ena.initializeBar0 cfg (zeroPhysRange Uart.page (handoffRam w))).ram⟩ : BootNic) = d at eq
      generalize Ena.initializeBar0 cfg (zeroPhysRange Uart.page (handoffRam w)) = z at eq init
      subst d
      exact init
  refine ⟨en.mac,en.bar,en.dma,?_,?_,en.cursor⟩
  · rw [hn]
    exact id.1
  · rw [hn,hm]
    exact id.2.frame (installed_bar hb.1 e d.ram _)

end Kernel.Proofs.Direct.Service
