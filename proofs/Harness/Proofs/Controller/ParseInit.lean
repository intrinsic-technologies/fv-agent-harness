import Harness.Proofs.Controller.ParseHeader
import Harness.Proofs.Controller.ParseLoopSites
import Harness.Proofs.Controller.ParseRegisters
import Harness.Proofs.Controller.ParseFlow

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

theorem init (p : FrameAt img s 0x4e7 26 vs) (f : parseCode.found img)
    (space : Storage s) (sp : stackPtr s = savedSP) (base : gpr s 5 = basePtr)
    (total : gpr s 7 = word size) (n : gpr s 9 = word cnt) (fit : 0 < cnt ∧ cnt ≤ 8)
    (known : Known s keys) :
    ∃ t, Compiled.Cursor parseCode s t 0x520 ∧ Active img t 0x520 ∧
      Loop t size cnt 0 1 0 keys.length := by
  obtain ⟨a,pa,ea⟩ := at4e7 (Compiled.start (p.site f))
  obtain ⟨b,pb,eb⟩ := at4eb pa
  obtain ⟨c,pc,ec,fc⟩ := at4f0 pb
  obtain ⟨d,pd,ed,fd⟩ := at4f3 pc
  obtain ⟨e,pe,ee⟩ := at4f7 pd
  have nonzero : (word cnt == 0) = false :=
    beq_eq_false_iff_ne.mpr (distinct (i := cnt) (j := 0) (by omega) (by decide) (by omega))
  have num : gpr b 9 = word cnt := by rw [eb,ea]; exact n
  rw [fd,fc,num,nonzero] at pe
  rw [fc,num,nonzero] at ed
  have se := space.move (Binary.Change.still (lo := 0) (hi := 0) pe.mem)
  obtain ⟨g,pg,eg⟩ := at4fd pe (se.read _ _)
  rw [pe.mem,known.count,widen32 (idLimit known.fit)] at eg
  obtain ⟨h,ph,eh⟩ := at504 pg
  obtain ⟨j,pj,ej⟩ := at507 ph
  obtain ⟨m,pm,em⟩ := at50c pj
  obtain ⟨q,pq,eq⟩ := at513 pm
  obtain ⟨r,pr,er⟩ := at51a pq
  obtain ⟨t,pt,et⟩ := at51c pr
  rw [BitVec.xor_self] at eh er
  have top : gpr s 4 = savedSP := sp
  rw [top] at ea
  refine ⟨t,pt,⟨p.toPlaced.advance pt,space.move (Binary.Change.still (lo := 0) (hi := 0)
    pt.mem),?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩ <;>
    rw [et,er,eq,em,ej,eh,eg,ee,ed,ec,eb,ea]
  · rfl
  · exact base
  · exact total
  · exact n
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · intro _; exact narrow 0 _

end Parsing

end JobChannel.Controller
