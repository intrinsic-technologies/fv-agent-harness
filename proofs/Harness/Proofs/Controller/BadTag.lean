import Harness.Proofs.Controller.BadBody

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

variable {tool : Harness.Tool} {stage : Limit} {offset height len : Nat}
  {more tail candidate pad after : Bytes} {m w y₀ z : X86.State σ}
open _root_.JobChannel.Harness

variable [StackModel σ]

theorem missingTag (p : Active img s 0x520) (f : parseCode.found img)
    (l : Loop s size cnt idx size calls seen) (pending : idx < cnt) : BadRow img s := by
  obtain ⟨a,pa,ea,fa⟩ := at520 (p.start f)
  obtain ⟨t,pt,et⟩ := at522 pa
  have endAt : cond a 5 = false := by
    rw [fa,dword,dword,l.offset,l.total,beq_self_eq_true]; rfl
  rw [endAt] at pt
  have path := p.same (p := locals) pt (et.trans ea)
  exact (fail524 path.atEnd f (by rw [octet,et,ea]; exact l.pending pending)).before path

variable [Separate σ]

omit [StackModel σ] in
theorem invalidTag (p : Active img s 0x520) (f : parseCode.found img)
    (l : Loop s size cnt idx pos calls seen) (r : InBounds size cnt idx pos calls seen)
    (bytes : Suffix s pos size (tag :: rest)) (bad : ¬ tag.toNat ≤ 7) : BadRow img s := by
  obtain ⟨a,pa,ea⟩ := available (p.atPc.site f) l r
  have entry := p.same (p := fields idx 0) pa ea
  obtain ⟨b,pb,q,lb⟩ := pick entry.atEnd f (l.same ea) r
    (bytes.move entry.patch (fieldSafe _ _))
  have address : gpr b 1 + (gpr b 10 <<< 0) + 0 = field idx 0 := by
    rw [lb.row,lb.items,rowZero]
  obtain ⟨c,w⟩ := at541 (q.atPc.site f) (by rw [address]; exact rowPort q.space r.limit (by decide))
  rw [address] at w
  have flow := q.setField w r.limit
  obtain ⟨d,pd,ed,fd⟩ := at545 (flow.atEnd.start f)
  obtain ⟨t,pt,et⟩ := at548 pd
  have byte := tag.toNat_lt
  rw [fd,dword,w.regs,lb.value,UTF8.byte32,natWord32 (by omega),decide_eq_false bad] at pt
  have path := flow.join (flow.atEnd.same pt (et.trans ed))
  have badRow := fail54a path.atEnd f (by rw [octet,et,ed,w.regs]; exact lb.pending r.more)
  exact badRow.before (entry.join ((Flow.mk q (.parser pb.encoded) (.still pb.mem)).join path))

omit [Bindings] in
theorem toolTag (bound : tag.toNat ≤ 7) (arg : tag ≠ 7) : ∃ tool : Tool, tag = tool.tag := by
  have ne : tag.toNat ≠ 7 := fun eq => arg (UInt8.toNat_inj.mp eq)
  by_cases e0 : tag.toNat = 0
  · exact ⟨.listDir, UInt8.toNat_inj.mp e0⟩
  by_cases e1 : tag.toNat = 1
  · exact ⟨.readFile, UInt8.toNat_inj.mp e1⟩
  by_cases e2 : tag.toNat = 2
  · exact ⟨.writeFile, UInt8.toNat_inj.mp e2⟩
  by_cases e3 : tag.toNat = 3
  · exact ⟨.stat, UInt8.toNat_inj.mp e3⟩
  by_cases e4 : tag.toNat = 4
  · exact ⟨.chmod, UInt8.toNat_inj.mp e4⟩
  by_cases e5 : tag.toNat = 5
  · exact ⟨.rename, UInt8.toNat_inj.mp e5⟩
  exact ⟨.run, UInt8.toNat_inj.mp (by change tag.toNat = 6; omega)⟩

end Parsing

end JobChannel.Controller
