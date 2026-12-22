import Kernel.Proofs.PrepNmiFlags
import Kernel.Proofs.EntryRestoreRepReady
import Kernel.Proofs.ByteFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EntryRestore.Rep.Wipe
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.PageTable
open Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Statement
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def filled (j : Wipe) (i : Nat) (m : Ram) := Bytes m j.base.toNat (8*i) (fun _ => 0)
def endPc (j : Wipe) := BitVec.add j.pc 3
def update (j : Wipe) (i : Nat) (regs : Runtime.Array 32 Addr) :=
  Vector.set (Vector.set regs 7 (j.addr i)) 1 (BitVec.ofNat 64 (j.count-i))

variable {j : Wipe} {i k : Nat} {w : InitialWorld} {e : PlatformEnv}
  {a b c d : PlatformState} {o r : StepObs} {sig : SignalSchedule} {m n : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem addr_next (j : Wipe) (i : Nat) : j.addr (i+1) = j.addr i + 8 := by
  rw [addr,addr,Nat.mul_succ,BitVec.ofNat_add,← BitVec.add_assoc]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem filled.frame (h : j.filled i m) (hi : i ≤ j.count) (hw : valid w)
    (f : Frame (Resume.StableByte w) m n) : j.filled i n := by
  have := j.limit
  refine Bytes.frame h f (by omega) ?_
  intro p hp
  exact stable (j := j) ⟨hp.1,Nat.lt_of_lt_of_le hp.2 (by omega)⟩ hw

omit [Kernel.Proofs.NetworkConfig] in
theorem Cursor.progress (h : Cursor j i a)
    (svc : Nmi.LiveServiced w e a (j.postCpu i e a) c o) (hw : valid w)
    (prefixZero : j.filled i a.cpu.external) : j.filled (i+1) c.cpu.external := by
  have lim := j.limit
  have hi := h.left
  refine filled.frame (m := (j.postCpu i e a).external.ram) ?_ hi hw
    (svc.frame.mono fun _ hp => hp.2)
  have atPtr : j.ptr i = BitVec.ofNat 64 (j.base.toNat+8*i) := by
    rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rfl
  rw [h.store,bus_store_ram,atPtr,filled,Nat.mul_succ]
  apply Bytes.append
  · refine Bytes.frame prefixZero (P := Window j.base.toNat (8*i)) ?_ (by omega) (fun _ hp => hp)
    exact away _ _ _ (by change j.base.toNat + 8*i + 8 ≤ 2^64; omega)
      (fun _ curr pre => Nat.not_lt_of_ge curr.1 pre.2)
  · exact store_zero_bytes _ _

omit [Kernel.Proofs.NetworkConfig] in
theorem Cursor.sub (h : Cursor j i a) :
    regRcx a.cpu - 1 = BitVec.ofNat 64 (j.count-(i+1)) := by
  have := h.left
  rw [h.remaining,show j.count-i = (j.count-(i+1))+1 by omega,BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

omit [Kernel.Proofs.NetworkConfig] in
theorem Cursor.last (h : Cursor j i a) : regRcx a.cpu - 1 = 0 ↔ i+1 = j.count := by
  have := j.limit
  have := h.left
  rw [h.sub,addr_eq,addr_nat (by omega)]
  change j.count-(i+1) = 0 ↔ _
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Cursor.nextIp (h : Cursor j i a)
    (svc : Nmi.LiveServiced w e a (j.postCpu i e a) c o) :
    c.cpu.RIP = if i+1 = j.count then j.endPc else j.pc := by
  have eq : c.cpu.RIP = if regRcx a.cpu - 1 = 0 then nextIP .q a.cpu else a.cpu.RIP :=
    congrArg (·.RIP) svc.cpu
  simp only [eq,h.last,nextIP,h.ip]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem Cursor.regs (h : Cursor j i a)
    (svc : Nmi.LiveServiced w e a (j.postCpu i e a) c o) :
    c.cpu.GPR = j.update (i+1) a.cpu.GPR := by
  rw [update,← h.sub,j.addr_next,← h.dst]
  exact congrArg (·.GPR) svc.cpu

theorem Cursor.finished (h : Cursor j i a) (pre : Live.Ready w e (normalized a))
    (svc : Nmi.LiveServiced w e a (j.postCpu i e a) c o)
    (last : i+1 = j.count) : Live.Ready w e c := by
  have eq : c.cpu.Repeat_String_Operation = (regRcx a.cpu - 1 != 0) :=
    congrArg (·.Repeat_String_Operation) svc.cpu
  have clear : c.cpu.Repeat_String_Operation = false := by rw [eq,h.last.mpr last]; rfl
  have out := h.ready pre svc
  rw [normalized_eq clear (Cursor.flags pre svc).2] at out
  exact out

theorem Cursor.more (h : Cursor j i a) (pre : Live.Ready w e (normalized a))
    (svc : Nmi.LiveServiced w e a (j.postCpu i e a) c o)
    (hi : i+1 < j.count) : Cursor j (i+1) c := by
  have hw := pre.cpu.world
  refine ⟨hi,(h.nextIp svc).trans (ite_eq_right (Nat.ne_of_lt hi)),?_,?_,?_,?_,?_,?_,
    h.pt.frame (h.tables svc hw),?_⟩
  · simp only [regRdi,h.regs svc,update,Vector.getElem_set]
    rfl
  · simp only [regRax,h.regs svc,update,Vector.getElem_set]
    exact h.zero
  · simp only [regRcx,h.regs svc,update,Vector.getElem_set]
    rfl
  · rw [svc.cpu]
    exact h.es
  · rw [(Cursor.flags pre svc).1]
    exact (extract_clear a.cpu.RFLAGS 10 (by decide) (by decide)).trans h.df
  · exact (congrArg (·.CR3) svc.cpu).trans h.root
  · intro p hp
    rw [svc.frame _ (stable hp hw).2,h.store,bus_store_ram]
    exact memStore_isSome _ _ _ _ (h.mem p hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem resumedFlags (trip : Resume.RoundTrip w e sig k a d c o r) :
    (normalized c).cpu.RFLAGS = (normalized a).cpu.RFLAGS := by
  change PrepNmi.clean c.cpu.RFLAGS = PrepNmi.clean a.cpu.RFLAGS
  rw [PrepNmi.clean_mask,PrepNmi.clean_mask]
  exact trip.restore.resumes.2.2.2.1

omit [Kernel.Proofs.NetworkConfig] in
theorem Cursor.resume (h : Cursor j i a) (hw : valid w)
    (trip : Resume.RoundTrip w e sig k a d c o r)
    (es : c.cpu.ES = a.cpu.ES) (root : c.cpu.CR3 = a.cpu.CR3) : Cursor j i c := by
  have ip := trip.restore.resumes.2.1
  have gpr := trip.restore.resumes.2.2.1
  refine ⟨h.left,ip.trans h.ip,?_,?_,?_,es.symm ▸ h.es,?_,root.trans h.root,
    h.pt.frame (trip.restore.frame.mono fun _ hp =>
      Inputs.stable hw (Inputs.tables hp)),?_⟩
  · rw [regRdi,gpr]
    exact h.dst
  · rw [regRax,gpr]
    exact h.zero
  · rw [regRcx,gpr]
    exact h.remaining
  · have eq := congrArg (fun x => BitVec.extractLsb' 10 1 x) (resumedFlags trip)
    exact (extract_clear c.cpu.RFLAGS 10 (by decide) (by decide)).symm.trans
      (eq.trans ((extract_clear a.cpu.RFLAGS 10 (by decide) (by decide)).trans h.df))
  · intro p hp
    rw [trip.restore.frame _ (stable hp hw)]
    exact h.mem p hp

end Kernel.Proofs.Direct.EntryRestore.Rep.Wipe
