import Harness.Proofs.Controller.CommandHeaderSites
import Harness.Proofs.Controller.DispatchStores
import Harness.Proofs.Controller.SizeDigit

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

namespace Dispatch
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v sp fp : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot yes no : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}
variable {idx seen size : Nat} {tool : Harness.Tool} {out gap : Bytes}
variable {cnt turn before current num : Nat} {args extra prior history : Bytes}
  {batch todo xs : List Harness.Item} {records : List Harness.Record} {entry : Harness.Record}
  {k1 k2 : List Bytes} {rc : Word}

variable [Separate σ]

def commandSizePC (k : Nat) := if k < 4 then 0x330 else 0x344

structure CommandDigits (img : ByteArray) (origin : X86.State σ) (k : Nat)
    (s : X86.State σ) : Prop where
  pos : Placed img s (commandSizePC k)
  saved : Keep origin s [0,1,2]
  shift : gpr s 1 = shiftWord k
  ptr : gpr s 0 = bump sizeAddr k

theorem commandDigit (file : dispatchCode.found img) (p : CommandDigits img origin k s) (ok : k < 4)
    (space : Span s sizeAddr 4) :
    ∃ t, Compiled.ByteStep dispatchCode s t (bump sizeAddr k) (ofLength (dword origin 15) k) ∧
      CommandDigits img origin (k+1) t := by
  have pos := p.pos
  rw [commandSizePC,ite_eq_left ok] at pos
  obtain ⟨a,ha,ea⟩ := at330 (Compiled.start (pos.site file))
  obtain ⟨b,hb,eb⟩ := at333 ha
  have addr : gpr b 0 + 0 = bump sizeAddr k := by
    rw [eb,ea]; exact (BitVec.add_zero _).trans p.ptr
  have shift : shiftCount 32 (octet a 1) = k*8 := by
    have cx : gpr a 1 = shiftWord k := by rw [ea]; exact p.shift
    rw [octet,cx,shift_count ok]
  have data : dword a 2 = dword origin 15 := by
    rw [dword,ea]; exact (low32 _).trans (p.saved.dword _ (by decide))
  have byte : UInt8.ofBitVec (octet b 2) = ofLength (dword origin 15) k := by
    rw [octet,eb,shift,data]; exact length_byte _ _
  have sb := space.move (Binary.Change.still (lo := 0) (hi := 0) hb.mem)
  obtain ⟨u,w⟩ := at335 hb.toSite (by rw [addr]; exact sb.bytes _ ok)
  rw [addr] at w
  have base : 0x100001000 ≤ (bump sizeAddr k).toNat := by
    rw [bumpNat (by have := sb.bound; omega)]
    exact Nat.le_trans (by decide : 0x100001000 ≤ sizeAddr.toNat) (Nat.le_add_right ..)
  have pu := (pos.advance hb).modified w.change base w.ready w.rip
  obtain ⟨v,hv,ev⟩ := at337 (Compiled.start (pu.site file))
  obtain ⟨y,hy,ey⟩ := at33b hv
  obtain ⟨z,hz,ez,test⟩ := at33e hy
  obtain ⟨t,ht,et⟩ := at342 hz
  have cx : gpr y 1 = shiftWord (k+1) := by
    have old : gpr u 1 = shiftWord k := by rw [w.regs,eb,ea]; exact p.shift
    rw [ey,ev,old]; exact next_shift _
  rw [test,cx,back_edge ok] at ht
  simp only [decide_eq_true_eq] at ht
  have kept : Keep s t [0,1,2] := by
    intro r off
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at off
    rw [et,ez,ey,ev,w.regs,eb,ea]
    simp only [setReg,off.1,off.2.1,off.2.2,↓reduceIte]
  refine ⟨t,w.pass hb ht byte,pu.advance ht,
    fun r free => (kept r free).trans (p.saved r free),by rw [et,ez]; exact cx,?_⟩
  have old : gpr v 0 = bump sizeAddr k := by rw [ev,w.regs,eb,ea]; exact p.ptr
  rw [et,ez,ey,old,bump_add]; rfl

theorem putCommandSize (file : dispatchCode.found img) (p : CommandDigits img origin 0 s)
    (space : Span s sizeAddr 4) :
    ∃ t, Compiled.Route dispatchCode s t ∧ Placed img t 0x344 ∧ Keep origin t [0,1,2] ∧
      Binary.Change s t sizeAddr.toNat (sizeAddr.toNat+4) ∧
      Resident t.external sizeAddr (le32 (dword origin 15).toNat) := by
  obtain ⟨t,path,last,ch,mem⟩ := Compiled.fillAt dispatchCode (le32 (dword origin 15).toNat)
    (CommandDigits img origin) space.bound p (by
      intro i lt b state delta
      rw [← digitValue _ lt]
      exact commandDigit file state lt (space.move delta))
  exact ⟨t,path,last.pos,last.saved,ch,mem⟩

end Dispatch

end JobChannel.Controller
