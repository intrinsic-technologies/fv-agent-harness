import Harness.Proofs.Controller.EscapeLookup
import Harness.Proofs.Controller.EscapeStores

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

namespace Writing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v sp fp : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}

open _root_.JobChannel.Harness

def hexPrefix : Bytes := [92,117,48,48]

def control (ch : UInt8) : Bytes :=
  hexPrefix ++ [digit (ch.toNat/16)] ++ [digit (ch.toNat%16)]

omit [Bindings] in
theorem hexPrefixBytes : ∀ i, ∀ h : i < hexPrefix.length, storedByte (0x3030755c#32) i = hexPrefix[i] := by
  have all : ∀ i : Fin 4, storedByte (0x3030755c#32) i.val = hexPrefix[i.val] := by decide +kernel
  exact fun i h => all ⟨i,h⟩

variable [Separate σ]

theorem makeToken (p : At img s 0xbb8 escapeSP) (f : Routines img ed) (r : Constants s ed)
    (value : dword s 0 = word32 ch.toNat) (bp : gpr s 5 = escapeBP) (b : Buffer s d) :
    ∃ t, Along img s t 0xbdc escapeSP ∧ Fixed s t ∧ Buffer t d ∧
      Resident t.external tokenAddr (control ch) := by
  obtain ⟨a,wa⟩ := atbb8 (p.point.site f.escape) (by rw [bp]; exact p.space.stack.write _ _)
  rw [bp,show escapeBP + -46#64 = tokenAddr from rfl] at wa
  have pa := p.spill wa
  have mem : Resident a.external tokenAddr hexPrefix := wa.bytes (by decide) rfl hexPrefixBytes
  have buf := b.later wa.change (by decide) (by decide)
  obtain ⟨u,pu,ku,su,cur,base,first⟩ := highDigit pa.last f (r.move pa.delta)
    (ch := ch) (by rw [dword,wa.regs]; exact value)
  have before := pa.extend pu su
  have keep := ((Fixed.refl s).same wa.regs).then ku
  have frame := keep.bp.trans bp
  obtain ⟨c,wc⟩ := atbcf pu.toSite
    (by rw [frame]; exact before.last.space.stack.write _ _)
  rw [frame,first,show escapeBP + -42#64 = bump tokenAddr 4 from rfl] at wc
  have pc := before.join (before.last.byte wc)
  have high : Resident c.external tokenAddr (hexPrefix ++ [digit (ch.toNat/16)]) :=
    (wc.change.resident (by rw [pu.mem]; exact mem) (by decide) (by decide)).append
      (oneByte wc.read)
  have buf' := (unchanged buf pu.mem).later wc.change (by decide) (by decide)
  have v : dword c 0 = word32 ch.toNat := by
    rw [dword,wc.regs]
    change dword u 0 = _
    rw [cur,dword,wa.regs]; exact value
  obtain ⟨m,pm,km,sm,second⟩ := lowDigit pc.last f (r.move pc.delta) v (by rw [wc.regs,base])
  have prev := pc.extend pm sm
  have left := (keep.same wc.regs).then km
  have fp := left.bp.trans bp
  obtain ⟨t,wt⟩ := atbd9 pm.toSite
    (by rw [fp]; exact prev.last.space.stack.write _ _)
  rw [fp,second,show escapeBP + -41#64 = bump tokenAddr 5 from rfl] at wt
  have rest : Resident t.external tokenAddr (hexPrefix ++ [digit (ch.toNat/16)]) := by
    refine wt.change.resident (by rw [pm.mem]; exact high) ?_ (by decide)
    rw [List.length_append,List.length_singleton]; decide
  exact ⟨t,prev.join (prev.last.byte wt),left.same wt.regs,
    (unchanged buf' pm.mem).later wt.change (by decide) (by decide),
    rest.append (oneByte wt.read)⟩

end Writing

end JobChannel.Controller
