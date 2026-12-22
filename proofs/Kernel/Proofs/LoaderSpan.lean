import Kernel.Proofs.LoaderSpanEntry
import Kernel.Proofs.LoaderSpanRelocate

namespace Kernel.Proofs.Direct.LoaderSpan

open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {m r : Ram} {l : Loader} {w : InitialWorld} {env : PlatformEnv} {cpu : X86.State Ram}
variable {a : Addr} {s : PhysRange} {i : Nat} {bytes : ByteArray}

def inputBytes (l : Loader) (w : InitialWorld) (p : Addr) : Prop :=
  ∃ region ∈ l.spans w, region.contains p

theorem input_at (hf : Frame (inputBytes l w) m r) (atIndex : (l.spans w)[i]? = some s) :
    Frame s.contains m r :=
  hf.mono fun _ hp => ⟨s, List.mem_of_getElem? atIndex, hp⟩

theorem read32 (hf : Frame s.contains m r) (safe : SafeSpan s)
    (lo : s.base.toNat ≤ a.toNat) (hi : a.toNat + 4 ≤ s.base.toNat + s.size) :
    ramReadU32 r a = ramReadU32 m a := by
  apply word32 hf
  intro j hj
  have := safe_fits safe
  unfold PhysRange.contains
  rw [addr_sum _ _ (by omega)]
  omega

theorem read64 (hf : Frame s.contains m r) (safe : SafeSpan s)
    (lo : s.base.toNat ≤ a.toNat) (hi : a.toNat + 8 ≤ s.base.toNat + s.size) :
    ramReadU64 r a = ramReadU64 m a := by
  apply hf.read_word8
  intro j hj
  have := safe_fits safe
  unfold PhysRange.contains
  rw [addr_sum _ _ (by omega)]
  omega

theorem Module.input_frame (x : Module l w m i a bytes) (h : l.Valid w env m)
    (hf : Frame (inputBytes l w) m r) : Module l w r i a bytes := by
  refine x.frame (input_at hf (span_at x.source x.file)) ?_
  have all : Frame (PhysRange.mk l.mods (16*l.sources.length)).contains m r :=
    input_at hf (i := 3) rfl
  have hi := (List.getElem?_eq_some_iff.mp x.source).choose
  have lim : l.mods.toNat + 16*l.sources.length ≤ 2^64 := safe_fits (descriptors_ok h).1
  have eq : (descriptor l i).toNat = l.mods.toNat + 16*i := addr_sum _ _ (by omega)
  apply all.mono
  intro p hp
  change (descriptor l i).toNat ≤ p.toNat ∧ p.toNat < (descriptor l i).toNat + 16 at hp
  change l.mods.toNat ≤ p.toNat ∧ p.toNat < l.mods.toNat + 16*l.sources.length
  omega

theorem valid_frame (h : l.Valid w env m) (hf : Frame (inputBytes l w) m r) :
    l.Valid w env r := by
  constructor
  · have info : Frame (PhysRange.mk l.info 52).contains m r := input_at hf (i := 0) rfl
    have safe := (info_ok h).1
    have lim : l.info.toNat + 52 ≤ 2^64 := safe_fits safe
    have field (x : Addr) (hx : x.toNat ≤ 48) :
        ramReadU32 r (l.info + x) = ramReadU32 m (l.info + x) := by
      apply read32 info safe
      · change l.info.toNat ≤ _
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
        omega
      · change _ ≤ l.info.toNat + 52
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
        omega
    rw [read32 info safe (a := l.info) (Nat.le_refl _) (Nat.add_le_add_left (show 4 ≤ 52 by decide) _),
      field 16 (by decide), field 20 (by decide), field 24 (by decide),
      field 44 (by decide), field 48 (by decide)]
    exact h.mbiHeader
  · refine ⟨h.memoryMap.1, ?_, h.memoryMap.2.2⟩
    intro i e hi
    have map : Frame (PhysRange.mk l.map (24*l.entries.length)).contains m r :=
      input_at hf (i := 1) rfl
    have safe := (map_ok h).1
    have lim : l.map.toNat + 24*l.entries.length ≤ 2^64 := safe_fits safe
    have index := (List.getElem?_eq_some_iff.mp hi).choose
    let p := l.map + BitVec.ofNat 64 (24*i)
    have eq : p.toNat = l.map.toNat + 24*i := addr_sum _ _ (by omega)
    have add (x : Addr) (hx : x.toNat ≤ 20) : (p+x).toNat = p.toNat + x.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have off4 := add 4 (by decide)
    have off12 := add 12 (by decide)
    have off20 := add 20 (by decide)
    simp only [BitVec.reduceToNat] at off4 off12 off20
    dsimp only
    rw [read32 map safe (a := p) (by change l.map.toNat ≤ _; omega)
        (by change _ ≤ l.map.toNat + 24*l.entries.length; omega),
      read64 map safe (a := p+4) (by change l.map.toNat ≤ _; omega)
        (by change _ ≤ l.map.toNat + 24*l.entries.length; omega),
      read64 map safe (a := p+12) (by change l.map.toNat ≤ _; omega)
        (by change _ ≤ l.map.toNat + 24*l.entries.length; omega),
      read32 map safe (a := p+20) (by change l.map.toNat ≤ _; omega)
        (by change _ ≤ l.map.toNat + 24*l.entries.length; omega)]
    exact h.memoryMap.2.1 i e hi
  · obtain ⟨safe,small,form,read⟩ := h.commandLine
    have cmd : Frame (PhysRange.mk l.cmd (l.command.size+1)).contains m r :=
      input_at hf (i := 2) rfl
    have fits : l.cmd.toNat + 256 ≤ 2^64 := safe_fits safe
    refine ⟨safe,small,form,?_⟩
    exact (cmd.read_slice _ _ (fun _ hi => member (by omega) hi)).trans read
  · refine ⟨h.modules.1, ?_⟩
    intro i bytes file
    obtain ⟨a,x⟩ := lookup h file
    have y := x.input_frame h hf
    exact ⟨a,y.source,y.lo,y.start,y.stop,y.read,y.service,y.tools,y.stage⟩
  · refine ⟨h.spanLayout.1, ?_, h.spanLayout.2.2⟩
    intro s hs
    obtain ⟨safe,backed⟩ := h.spanLayout.2.1 s hs
    exact ⟨safe,backed_frame backed (hf.mono fun _ hp => ⟨s,hs,hp⟩)⟩

variable [Kernel.Proofs.NetworkConfig]

theorem original (entry : LongEntry pin l env cpu) (h : l.Valid w env cpu.external) :
    ∃ raw : Ram, Backed raw ⟨0x100000,0x3ff00000⟩ ∧ Backed raw ⟨0x100000000,0x3f00000000⟩ ∧
      Frame (inputBytes l w) raw cpu.external ∧ l.Valid w env raw := by
  obtain ⟨raw,lo,hi,keep⟩ := long_frame entry
  have frame : Frame (inputBytes l w) raw cpu.external := by
    rintro p ⟨s,mem,hp⟩
    exact keep s (h.spanLayout.2.1 s mem).1 p hp
  exact ⟨raw,lo,hi,frame,valid_frame h (fun p hp => (frame p hp).symm)⟩

end Kernel.Proofs.Direct.LoaderSpan
