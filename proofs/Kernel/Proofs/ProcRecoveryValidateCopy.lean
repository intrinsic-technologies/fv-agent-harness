import Kernel.Proofs.ProcRecoveryValidateArgs
import Kernel.Proofs.RoleLoaderBacking
import Kernel.Proofs.HighCopyArgs

namespace Kernel.Proofs.Direct.ProcRecovery.Validate
open X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader Kernel.Spec.World
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def preserved (s p : Addr) :=
  ¬ scratch p ∧ ¬ Window (s.toNat-104) 136 p

def outside (s p : Addr) :=
  ¬ scratch p ∧ ¬ Window (s.toNat-104) 264 p

structure Read (s src info : Addr) (x y : View) : Prop where
  pc : y.pc = 0x205f7e
  sp : y.regs[4] = s+32
  bp : y.regs[5] = s+144
  error : y.regs[3] = negEnoexec
  r13 : y.regs[13] = info
  r15 : y.regs[15] = src
  frame : Frame (preserved s) (initial s x) y.ram

variable {s ret src info : Addr} {x y z : View}
variable {w : InitialWorld} {r : RoleLoader.Role} {m : Ram}

theorem Caller.frame (h : Caller s ret src info x)
    (f : Frame (preserved s) (initial s x) m) : Frame (outside s) x.ram m := by
  have := h.low
  refine (h.savedFrame.mono ?_).trans (f.mono ?_)
  · intro p a
    unfold outside Window at a
    unfold Window
    omega
  · intro p a
    exact ⟨a.1,fun b => a.2 ⟨b.1,by have := b.2; omega⟩⟩

theorem Caller.restore (h : Caller s ret src info x)
    (f : Frame (preserved s) (initial s x) m) : UserCopy.Words (s+104) ret x m := by
  have := h.low
  have addr : (s+104).toNat = s.toNat + 104 := addr_sum _ 104 (by have := h.high; omega)
  refine h.words.frame h.saved (f.mono ?_)
  intro p a
  unfold Window at a
  unfold preserved scratch Window
  omega

theorem Caller.moduleAfter (h : Caller s ret src info x)
    (f : Frame (preserved s) (initial s x) m) (d : Source.Module w r src x.ram) :
    Source.Module w r src m := by
  have := h.low
  have := h.descriptor.afterSp
  have fr := h.frame f
  refine d.frame (fr.mono ?_) (fr.mono ?_) h.input.2.1 h.input.1
  · intro p a
    have := RoleLoader.region_area r p a
    unfold RoleLoader.Area at this
    unfold outside scratch Window
    omega
  · intro p a
    have := h.afterSp
    have := h.separate
    unfold Window at a
    unfold outside scratch Window
    omega

theorem Copy.preserved (h : Caller s ret src info x) {a : Addr} (c : Copy s src info a x y) :
    Frame (Validate.preserved s) (initial s x) y.ram := by
  have := h.low
  refine (c.toNested.frame h).mono ?_
  intro p q
  unfold Validate.preserved Window at q
  unfold Table.keep Window
  omega

theorem Copy.caller (h : Caller s ret src info x) (c : Copy s src info r.source x y)
    (d : Source.Module w r src y.ram) (p : Present y.ram) :
    HighCopy.Caller (s+16) 0x205f7e elfEhdrAddr elfEhdrAddr r.source r.source 64 y := by
  have rd : HighCert.Read y.ram r.source r.source 64 := by
    simpa [bump] using d.image.sourceRead.sub 0 64 (by have := d.image.elf.1; omega)
  have wr : HighCert.Store y.ram elfEhdrAddr elfEhdrAddr 64 :=
    (RoleLoader.scratchStore p).sub 0 64 (by decide)
  have base : elfEhdrAddr.toNat = 0x629580 := rfl
  have addr : (s+16).toNat = s.toNat+16 := addr_sum _ 16 (by have := h.high; omega)
  obtain ⟨_,_,lo,hi⟩ := r.bounds
  have := h.low
  have := h.high
  refine ⟨⟨c.pc,?_,c.di,c.si,c.dx,h.localArea.sub 16 16 (by decide),by decide,?_⟩,
    fun _ => rd,fun _ => wr,fun _ => ?_,fun _ => ?_,fun _ => ?_⟩
  · simpa [BitVec.add_assoc] using c.sp
  · simpa [BitVec.add_assoc] using c.toNested.fetch
  all_goals unfold Separate <;> omega

abbrev Copied (s a : Addr) (y z : View) :=
  HighCopy.Post (s+16) 0x205f7e elfEhdrAddr elfEhdrAddr a 64 y z

theorem postCopy (h : Caller s ret src info x) (c : Copy s src info r.source x y)
    (d : Source.Module w r src y.ram) (u : Copied s r.source y z) :
    Read s src info x z ∧ HeaderBytes z.ram (r.bytes w) := by
  have base : elfEhdrAddr.toNat = 0x629580 := rfl
  have addr : (s+16).toNat = s.toNat+16 := addr_sum _ 16 (by have := h.high; omega)
  have := h.low
  refine ⟨⟨u.pc,?_,(u.regs 5 (by decide) (by decide)).trans c.bp,
    (u.regs 3 (by decide) (by decide)).trans c.error,
    (u.regs 13 (by decide) (by decide)).trans c.r13,
    (u.regs 15 (by decide) (by decide)).trans c.r15,(c.preserved h).trans (u.frame.mono ?_)⟩,?_⟩
  · simpa [BitVec.add_assoc] using u.sp
  · intro p q
    unfold preserved scratch Window at q
    unfold HighCopy.outside Window
    omega
  · have bytes := (source_ranges d.image.contents d.image.elf).1
    apply bytes.copy
    intro k hk
    have v := u.copied k hk
    unfold bump at v
    rw [show peek y.ram (r.source + BitVec.ofNat 64 k) =
      some (Kernel.Spec.Elf.baByte (r.bytes w) (0+k)) from bytes k hk] at v ⊢
    exact v

def headerCost := 25 + HighCopy.cost 64

end Kernel.Proofs.Direct.ProcRecovery.Validate
