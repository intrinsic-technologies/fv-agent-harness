import Kernel.Proofs.LoaderSpanLayout

namespace Kernel.Proofs.Direct.LoaderSpan

open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

structure Module (l : Loader) (w : InitialWorld) (m : Ram) (i : Nat) (a : Addr)
    (bytes : ByteArray) : Prop extends Contents m a bytes where
  source : l.sources[i]? = some a
  file : (Loader.modules w)[i]? = some bytes
  lo : 0x100000 ≤ a.toNat
  start : (ramReadU32 m (descriptor l i)).toNat = a.toNat
  stop : (ramReadU32 m (descriptor l i + 4)).toNat = a.toNat + bytes.size
  safe : SafeSpan ⟨a,bytes.size⟩
  descriptor_safe : SafeSpan ⟨descriptor l i,16⟩
  descriptor_backed : Backed m ⟨descriptor l i,16⟩
  service : i = 1 ∨ i = 3 → PhysRange.disjoint ⟨0x900000,w.elfService.size⟩ ⟨a,bytes.size⟩
  tools : i = 3 → PhysRange.disjoint ⟨0xb00000,w.elfTools.size⟩ ⟨a,bytes.size⟩
  stage : bootScratch.disjoint ⟨a,bytes.size⟩


variable {l : Loader} {w : InitialWorld} {env : PlatformEnv}
variable {m r t : Ram} {i j : Nat} {a b : Addr} {bytes other : ByteArray}

theorem lookup (h : l.Valid w env m) (file : (Loader.modules w)[i]? = some bytes) :
    ∃ a, Module l w m i a bytes := by
  obtain ⟨a,src,lo,start,stop,read,service,tools,stage⟩ := h.modules.2 i bytes file
  obtain ⟨safe,backed⟩ := span_ok h (span_at src file)
  obtain ⟨desc,back⟩ := descriptor_ok h (List.getElem?_eq_some_iff.mp src).choose
  exact ⟨a,.of_read (safe_fits safe) backed read,src,file,lo,start,stop,safe,desc,back,
    service,tools,stage⟩

theorem lookup_index (h : l.Valid w env m) (hi : i < (Loader.modules w).length) :
    ∃ a, Module l w m i a (Loader.modules w)[i] :=
  lookup h (List.getElem?_eq_getElem hi)

theorem service (h : l.Valid w env m) : ∃ a, Module l w m 0 a w.elfService :=
  lookup h rfl

theorem tools (h : l.Valid w env m) : ∃ a, Module l w m 1 a w.elfTools :=
  lookup h rfl

theorem host (h : l.Valid w env m) : ∃ a, Module l w m 2 a (w.payload 3) :=
  lookup h rfl

theorem controller (h : l.Valid w env m) : ∃ a, Module l w m 3 a w.elfController :=
  lookup h rfl

theorem Module.separate (x : Module l w r i a bytes) (y : Module l w t j b other)
    (h : l.Valid w env m) (ne : i ≠ j) : PhysRange.disjoint ⟨a,bytes.size⟩ ⟨b,other.size⟩ :=
  LoaderSpan.separate h (span_at x.source x.file) (span_at y.source y.file) (by omega)

theorem Module.apart (x : Module l w r i a bytes) (y : Module l w t j b other)
    (h : l.Valid w env m) (ne : i ≠ j) : Apart (PhysRange.mk b other.size).contains a bytes.size :=
  separate_apart (x.separate y h ne) x.fits

end Kernel.Proofs.Direct.LoaderSpan
