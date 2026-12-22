import Harness.Proofs.Controller.ParseAllowed
import Harness.Proofs.Controller.ParseIdLocals
import Harness.Proofs.Controller.ParseCharSites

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
variable [DataModel σ] {cnt size calls idx seen off : Nat}
  {ch tag : UInt8} {name body rest : Bytes} {keys olds : List Bytes}
  {item : Harness.Item} {batch todo : List Harness.Item} {call : Harness.Call}

def TestStep (s t : X86.State σ) : Prop := Keep s t [12]

section
omit [Bindings] translation events [MemoryModel σ] [DataModel σ]

theorem TestStep.refl (s : X86.State σ) : TestStep s s := fun _ _ => rfl

theorem TestStep.same (h : TestStep s t) (e : gpr u = gpr t) : TestStep s u :=
  fun j free => by rw [e]; exact h j free

theorem TestStep.write (h : TestStep s t) (e : gpr u = setReg (gpr t) 12 v) :
    TestStep s u := by
  intro j free
  have ne : j ≠ 12 := fun eq => free (by rw [eq]; decide)
  rw [e]; simp only [setReg,ne,↓reduceIte]
  exact h j free

theorem TestStep.then (h : TestStep s t) (j : TestStep t u) : TestStep s u :=
  fun r free => (j r free).trans (h r free)

theorem TestStep.quiet (h : TestStep s t) : Quiet s t := by
  intro r free
  apply h
  intro hit
  rw [List.mem_singleton.mp hit] at free
  exact free (by decide)

end

theorem digits (h : Site parseCode s 0x75c) (v : gpr s 2 = ch.toBitVec.setWidth 64) :
    ∃ t, Compiled.Cursor parseCode s t (if digit ch then 0x730 else 0x766) ∧ TestStep s t := by
  obtain ⟨a,pa,ea⟩ := at75c (Compiled.start h)
  obtain ⟨b,pb,eb,fb⟩ := at760 pa
  obtain ⟨t,pt,et⟩ := at764 pb
  rw [fb,octet,ea,v] at pt
  exact ⟨t,pt,(((TestStep.refl s).write ea).same eb).same et⟩

theorem letters (h : Site parseCode s 0x766) (v : gpr s 2 = ch.toBitVec.setWidth 64) :
    ∃ t, Compiled.Cursor parseCode s t (if letter ch then 0x730 else 0x777) ∧ TestStep s t := by
  obtain ⟨a,pa,ea⟩ := at766 (Compiled.start h)
  obtain ⟨b,pb,eb⟩ := at769 pa
  obtain ⟨c,pc,ec⟩ := at76d pb
  obtain ⟨d,pd,ed,fd⟩ := at771 pc
  obtain ⟨t,pt,et⟩ := at775 pd
  have ax : octet a 12 = ch.toBitVec := by
    rw [octet,ea,dword,v,UTF8.byte32,widen32 (by have := ch.toNat_lt; omega),← UTF8.byteWord]
    exact octet_wide _
  have bx : octet b 12 = ch.toBitVec &&& 223 := by rw [octet,eb,ax]; exact narrow _ _
  have cx : octet c 12 = (ch.toBitVec &&& 223) + 165 := by rw [octet,ec,bx]; exact narrow _ _
  rw [fd,cx] at pt
  exact ⟨t,pt,(((((TestStep.refl s).write ea).write eb).write ec).same ed).same et⟩

end Parsing

end JobChannel.Controller
