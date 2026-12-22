import Harness.Proofs.Broker.WipeLoop
import Harness.Proofs.Broker.WriteFrame

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}
namespace Binary

variable [DataModel σ] {img : ByteArray} {code : Region} {i j n lo hi : Nat}
  {origin a b : X86.State σ} {x y : Word} {d data raw : Bytes} {vs : List Word}
variable {k : Nat} {ra : Word}

structure Wiped (s t : X86.State σ) (x : Word) (n : Nat) : Prop where
  ready : ReadyToStep t
  rip : t.RIP = stackTop s
  rsp : stackPtr t = stackPtr s + 8
  saved : Kept s t
  patch : ∃ a, Change s a floor (stackPtr s).toNat ∧ Change a t x.toNat (x.toNat+n)
  zeroed : Resident t.external x (List.replicate n 0)

theorem Wiped.change (h : Wiped s t x n) (low : lo ≤ floor) (high : (stackPtr s).toNat ≤ hi)
    (left : lo ≤ x.toNat) (right : x.toNat+n ≤ hi) : Change s t lo hi := by
  obtain ⟨a,fst,snd⟩ := h.patch
  exact (fst.expand low high).then (snd.expand left right)

theorem wipe [StackModel σ] [Separate σ] (code : wipeCode.found img)
    (p : Position img s 0x5f0 1 [ra]) (target : ra.toNat < memoryLimit σ)
    (space : WritableRange s x n)
    (apart : x.toNat + n ≤ floor ∨ (stackPtr s).toNat+8 ≤ x.toNat)
    (dst : gpr s 7 = x) (len : (gpr s 6).toNat = n) :
    ∃ t, LocalPath wipeCode s t ∧ Wiped s t x n := by
  obtain ⟨a,pa,sa⟩ := save5f0 (n := 0) code p
  obtain ⟨b,pb,initial⟩ := wipingStart code pa ((sa.saved 7 (by decide)).trans dst)
    (by rw [sa.saved 6 (by decide),len])
  have ch : Change s b floor (stackPtr s).toNat := sa.delta.then (.still pb.mem)
  have distance : (stackPtr a).toNat + 8 = (stackPtr s).toNat := sa.rsp
  obtain ⟨d,pd,final,delta,bytes⟩ := wipeLoop code initial (space.move ch)
    (by change x.toNat+n ≤ floor ∨ (stackPtr a).toNat+8*2 ≤ x.toNat; omega)
  have pos := final.pos
  rw [wipePC,ite_eq_left rfl] at pos
  obtain ⟨e,pe,re⟩ := restore60c code pos
  obtain ⟨t,last⟩ := ret (pe.site code) pe.bank.used.1 (by rw [pe.bank.top]; exact target) rfl rfl
  have path := LocalPath.cons (by rw [Member,p.rip]; decide) sa.single
    (pb.route.join (pd.join (.cons (by rw [Member,pos.rip]; decide) re.step
      (.cons (by rw [Member,pe.rip]; decide) last.step (.nil _)))))
  have sp : stackPtr d = stackPtr a := final.saved 4 (by decide)
  have rsp : stackPtr e = stackPtr s := by rw [re.rsp,sp]; exact sa.one
  have kept : Kept s e := by
    intro j m
    by_cases bp : j = 5
    · subst j; exact re.set
    have ne := untouchedSP m
    have nz : j ≠ 0 := (show ∀ i ∈ preserved, i ≠ 0 by decide) j m
    exact (re.keep j (by simp; exact ⟨ne,bp⟩)).trans
      ((final.saved j (by simp; exact ⟨nz,bp⟩)).trans (singleKept sa.saved _ m))
  have same := last.mem.trans re.mem
  exact ⟨t,path,last.ready,(last.rip.trans pe.bank.top).trans p.bank.top.symm,
    by rw [last.rsp,rsp],thenKept kept (singleKept last.keep),
    ⟨b,ch,delta.then (.still same)⟩,by rw [same]; exact bytes⟩

end Binary

end JobChannel.Broker.Linked
