import Harness.Proofs.Controller.ParsePatch
import Harness.Proofs.Controller.ParseRun
import Harness.Proofs.Broker.PutBlock

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

namespace Parsing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {cnt size calls idx seen next off : Nat}
  {ch tag : UInt8} {name body rest : Bytes} {keys olds : List Bytes}
  {item : Harness.Item} {batch todo : List Harness.Item} {call : Harness.Call}

structure Active (img : ByteArray) (s : X86.State σ) (i : Nat) : Prop where
  atPc : Placed img s i
  space : Storage s
  sp : gpr s 4 = frameSP
  bp : gpr s 5 = basePtr

structure Flow (img : ByteArray) (s t : X86.State σ) (j : Nat) (p : Limit) : Prop where
  atEnd : Active img t j
  route : CheckedRun s t
  patch : Patch s t p

variable {p q : Limit}

theorem Active.start (a : Active img s i) (f : parseCode.found img) :
    Compiled.Cursor parseCode s s i := (Compiled.start (a.atPc.site f))

theorem Active.read (a : Active img s i) (c : Compiled.Cursor parseCode s t j)
    (sp : gpr t 4 = gpr s 4) (bp : gpr t 5 = gpr s 5) :
    Flow img s t j p :=
  ⟨⟨a.atPc.advance c,a.space.move (Binary.Change.still (lo := 0) (hi := 0) c.mem),
      sp.trans a.sp,bp.trans a.bp⟩,.parser c.encoded,.still c.mem⟩

theorem Active.same (a : Active img s i) (c : Compiled.Cursor parseCode s t j)
    (eq : gpr t = gpr s) : Flow img s t j p :=
  a.read c (by rw [eq]) (by rw [eq])

theorem Flow.join (a : Flow img s t i p) (b : Flow img t u j p) : Flow img s u j p :=
  ⟨b.atEnd,a.route.join b.route,a.patch.then b.patch⟩

theorem Flow.extend (a : Flow img s t i p) (c : Compiled.Cursor parseCode t u j)
    (sp : gpr u 4 = gpr t 4) (bp : gpr u 5 = gpr t 5) :
    Flow img s u j p := a.join (a.atEnd.read c sp bp)

theorem Flow.expand (f : Flow img s t i p) (a : q.items ≤ p.items) (b : q.names ≤ p.names)
    (c : p.count = true → q.count = true) : Flow img s t i q :=
  ⟨f.atEnd,f.route,f.patch.expand a b c⟩

theorem Flow.local (f : Flow img s t i locals)
    (a : p.items ≤ row 8) (b : p.names ≤ key 4096) : Flow img s t i p :=
  f.expand a b (fun h => Bool.noConfusion h)

variable [Separate σ]

theorem Active.changed (a : Active img s i) (m : Patch s t p) (route : CheckedRun s t)
    (ready : ReadyToStep t) (rip : t.RIP = pcAt j)
    (sp : gpr t 4 = gpr s 4) (bp : gpr t 5 = gpr s 5) : Flow img s t j p :=
  ⟨⟨a.atPc.modified m.change (by decide) ready rip,a.space.move m.change,sp.trans a.sp,
    bp.trans a.bp⟩,route,m⟩

theorem Active.stored {val : BitVec n} (a : Active img s i)
    (w : Compiled.PutBlock s t j x val) (m : Patch s t p)
    (inside : 0x4c0 ≤ i ∧ i < 0x832 := by decide) : Flow img s t j p :=
  a.changed m (CheckedRun.single a.atPc.rip w.checked inside) w.ready w.rip
    (by rw [w.regs]) (by rw [w.regs])

theorem Active.spill {val : BitVec n} (a : Active img s i)
    (w : Compiled.PutBlock s t j x val)
    (lo : scratch.toNat ≤ x.toNat := by decide)
    (hi : x.toNat+n/8 ≤ savedSP.toNat := by decide)
    (inside : 0x4c0 ≤ i ∧ i < 0x832 := by decide) : Flow img s t j p :=
  a.stored w (Patch.local w.change lo hi) inside

theorem Active.setField {val : BitVec 32} (a : Active img s i) (w : Compiled.PutBlock s t j (field idx off) val)
    (index : idx < 8) (size : off + 4 ≤ 16 := by decide)
    (inside : 0x4c0 ≤ i ∧ i < 0x832 := by decide) : Flow img s t j (fields idx off) := by
  have high := rowOrder (i := idx+1) (j := 8) index
  rw [rowNext] at high
  refine a.stored w (Patch.field w.change ?_ ?_) inside
  · rw [rowNat index (by omega)]; exact Nat.le_refl _
  · rw [rowNat index (by omega)]; omega

omit [Separate σ] in
theorem load {val : BitVec n} (w : Compiled.PutBlock s t j x val)
    (size : n ≤ 128) (full : n % 8 = 0) :
    memLoad t.external x n = val := by
  rw [w.mem]
  exact memLoad_memStore_of_accessible _ _ full size _ w.access.mem w.access.low

end Parsing

end JobChannel.Controller
