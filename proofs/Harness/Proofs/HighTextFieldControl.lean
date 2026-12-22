import Harness.Proofs.HighTextFieldStep
import Harness.Proofs.HighTextHex

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Field.Checked
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)
open Transport (CertWalk ProtectedWalk SafeReturn)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {stop pc : Nat} {p : Word} {allow : Bool} {r : Option Bytes} {ch : UInt8}

variable {hi lo : UInt8}

def Outcome (s : X86.State σ) (stop n k : Nat) (allow : Bool) : Option (UInt8 × Bytes) → Prop
  | none => BothResult s stop none
  | some (_,ys) => Restart s stop n k allow ys

variable [StackModel σ] [Separate σ]

theorem consumePair (h : Run s t 0x2b96 stop n k allow (hi :: lo :: xs))
    (v : View t.external (gpr s 7) p (hi :: lo :: xs))
    (bound : p.toNat + (hi :: lo :: xs).length = stop)
    (ptr : gpr t 1 = p) (len : dword t 0 = word32 (hi :: lo :: xs).length) :
    Restart s stop n k allow xs := by
  obtain ⟨a,pa,ga⟩ := step2b96 (PrivateCursor.start h.toSite)
  have ha := h.write pa ga
  have cur : gpr a 12 + 0 = gpr s 7 := by rw [ha.regs.cur,wordZero]
  obtain ⟨b,w⟩ := step2b9a pa.toSite (by rw [cur]; exact ha.saved.live.write v.pointer)
  have hb := ha.toProtectedActive.put found w (by rw [cur]; exact v.pointer)
    (by rw [cur]; unfold Span; intros; right; omega)
  have size : dword b 0 = word32 (xs.length+2) := by rw [dword,w.regs,ga]; exact len
  obtain ⟨c,pc,gc⟩ := step2b9e (PrivateCursor.start hb.toSite)
  have hc := hb.move pc (by rw [gc]; rfl)
  have loc : gpr c 12 = gpr s 7 := by rw [gc,w.regs]; exact ha.regs.cur
  obtain ⟨d,q⟩ := step2ba1 pc.toSite (by rw [loc]; exact hc.saved.live.write v.count)
  have hd := hc.put found q (by rw [loc]; exact v.count)
    (by have := v.next; rw [loc]; unfold Span; intros; right; omega)
  have newlen : dword c 0 = word32 xs.length := by
    rw [dword,gc,size]
    change ((word32 (xs.length+2) + 0xfffffffe).setWidth 64).setWidth 32 = _
    rw [low32]; unfold Controller.word32
    rw [BitVec.ofNat_add,BitVec.add_assoc,show BitVec.ofNat 32 2 + 0xfffffffe = 0#32 by decide,
      BitVec.add_zero]
  have out := v.update (xs := [hi,lo]) (ys := xs) h.saved.live s (m' := d.external) (by
    rw [q.mem,loc,newlen,pc.mem,w.mem,cur,pa.mem,ga,ptr]; rfl)
  have regb : Regs s b n k allow := ha.regs.keep (fun _ _ => by rw [w.regs])
  have next : Run s d 0x2ba6 stop n k allow xs :=
    ⟨hd,(regb.write gc).keep (fun _ _ => by rw [q.regs]),
      bump p 2,out.1,advanceEnd (xs := [hi,lo]) (ys := xs) v bound⟩
  obtain ⟨u,pu,gu⟩ := step2ba6 (PrivateCursor.start hd.toSite)
  exact fromCount (next.same pu gu) (by rw [dword,gu,q.regs]; exact newlen)

theorem readPair (h : Run s t 0x2b3c stop n k allow (hi :: lo :: xs))
    (len : dword t 0 = word32 (hi :: lo :: xs).length) :
    Outcome s stop n k allow (decodePair (hi :: lo :: xs)) := by
  obtain ⟨p,v,bound⟩ := h.rem
  have cur : gpr t 12 + 0 = gpr s 7 := by rw [h.regs.cur,wordZero]
  obtain ⟨a,pa,ga⟩ := step2b3c (PrivateCursor.start h.toSite)
    (by rw [cur]; exact h.saved.live.read (.inl v.pointer))
  rw [cur,v.ptr] at ga
  have ha := h.write pa ga
  have src : ByteSource a (gpr a 1) (hi :: lo :: xs) := by
    rw [ga]
    exact Controller.UTF8.sameBytes (h.saved.live.source v.data v.read.range) pa.mem
  obtain ⟨b,pb,kb,high,low⟩ := pair pa.toSite src
  obtain ⟨u,pu,ku⟩ := controlGuard pb.toSite high low
  have keep : ∀ i ∈ ([0,1,3,4,5,12,13,14,15] : List Reg), gpr u i = gpr a i := by
    intro i hi
    obtain ⟨e,f⟩ := (show ∀ r ∈ ([0,1,3,4,5,12,13,14,15] : List Reg),
      r ∉ ([2,6,7] : List Reg) ∧ r ∉ ([6] : List Reg) by decide) i hi
    rw [ku _ f,kb _ e]
  have next := ha.move (chain pb pu) (by
    intro i mem
    exact keep _ ((show ∀ i ∈ Ulib.libFixed, i ∈ ([0,1,3,4,5,12,13,14,15] : List Reg)
      by decide) i mem)) (keep 5 (by decide))
  rw [decodePair]
  cases ok : control hi lo <;> rw [ok] at next
  · exact next.fail
  · exact consumePair next ((chain pa (chain pb pu)).mem.symm ▸ v) bound
      (by rw [keep 1 (by decide),ga]; rfl) (by rw [dword,keep 0 (by decide),ga]; exact len)

theorem afterU00 (h : Run s t 0x2b32 stop n k allow xs) :
    Outcome s stop n k allow (decodePair xs) := by
  obtain ⟨p,v,_⟩ := h.rem
  obtain ⟨a,pa,ga⟩ := step2b32 (PrivateCursor.start h.toSite)
    (by rw [h.regs.cur]; exact h.saved.live.read (.inl v.count))
  obtain ⟨b,pb,gb,fb⟩ := step2b37 pa
  obtain ⟨u,pu,gu⟩ := step2b3a pb
  have len : dword a 0 = word32 xs.length := by
    rw [dword,ga,h.regs.cur,v.len]; exact low32 _
  rw [fb,len,natWord32 v.small] at pu
  have next := h.move pu (by
    intro i mem
    have ne := (show ∀ i ∈ Ulib.libFixed, i ≠ 0 by decide) i mem
    rw [gu,gb,ga,setReg,ite_eq_right ne]) (by rw [gu,gb,ga]; rfl)
  have count : dword u 0 = word32 xs.length := by rw [dword,gu,gb]; exact len
  cases xs with
  | nil => exact next.fail
  | cons y ys =>
    cases ys with
    | nil => exact next.fail
    | cons z zs =>
      rw [decide_eq_false (by simp)] at next
      exact readPair next count

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Field.Checked
