import Harness.Proofs.ServiceLaunchHeader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Launch.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

open Kernel.Spec.Elf

section
omit [Bindings]

theorem reservePc (i : Nat) (lt : i < 1055) :
    (if !(BitVec.ofNat 64 (1+(i+1)) == 0x0420) then 0x18f9 else 0x190c : Nat) =
      loopAt 0x18f9 0x190c 1055 (i+1) := by
  rw [show (0x0420 : Word) = BitVec.ofNat 64 1056 by rfl,
    branchAt 0x18f9 0x190c 1056 _ (by omega) (by decide)]
  unfold loopAt
  split <;> split <;> omega

end

variable [DataModel σ] {p : ByteArray} {ok : Bool}

theorem reserveLoop (h : StartupCursor origin s 0x18f9)
    (page : Source s (gpr s 6) p) (idx : gpr s 1 = 1) (zero : gpr s 7 = 0)
    (init : dword s 0 = flag32 ok) :
    ∀ i, i ≤ 1055 → ∃ t, StartupCursor origin t (loopAt 0x18f9 0x190c 1055 i) ∧
      Keep s t [0,1] ∧ gpr t 1 = BitVec.ofNat 64 (1+i) ∧
      dword t 0 = flag32 (check (fun i => baByte p (1+i) == 0) ok i) := by
  intro i
  induction i with
  | zero => exact fun _ => ⟨s,h,fun _ _ => rfl,idx,init⟩
  | succ i ih =>
    intro le
    obtain ⟨a,ha,ka,ia,oa⟩ := ih (by omega)
    rw [loopAt,ite_eq_right (by omega)] at ha
    have addr : gpr a 6 + (gpr a 1 <<< 0) + 0 = bump (gpr s 6) (1+i) := by
      rw [ka 6 (by decide),ia,BitVec.shiftLeft_zero]; exact BitVec.add_zero _
    have src := page.same (ha.mem.trans h.mem.symm)
    obtain ⟨b,hb,gb,fb⟩ := at18f9 ha (by rw [addr]; exact src.read _ (by omega))
    rw [addr,src.value _ (by omega)] at fb
    obtain ⟨c,hc,gc⟩ := at18fd hb
    obtain ⟨d,hd,gd⟩ := at1900 hc
    obtain ⟨e,he,ge,f⟩ := at1903 hd
    obtain ⟨t,ht,gt⟩ := at190a he
    have next : gpr d 1 = BitVec.ofNat 64 (1+(i+1)) := by
      rw [gd,gc,gb]
      change gpr a 1 + 1 = _
      rw [ia,← Nat.add_assoc]; exact (BitVec.ofNat_add _ _).symm
    rw [f,next,reservePc _ le] at ht
    refine ⟨t,ht,?_,by rw [gt,ge]; exact next,?_⟩
    · intro j hj
      have same := ka j hj
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
      rw [gt,ge,gd,gc,gb]
      simp only [setReg,hj.1,hj.2,ite_false,same]
    · have z : dword b 7 = 0 := by rw [dword,gb,ka 7 (by decide),zero]; rfl
      have old : dword b 0 = _ := (show dword b 0 = dword a 0 by rw [dword,gb]; rfl).trans oa
      rw [fb,z,old,selectPad] at gc
      rw [dword,gt,ge,gd,gc,check]
      exact low32 _

theorem networkStart (h : StartupCursor origin s 0x18e5)
    (page : Source s (gpr s 6) p) :
    ∃ t, StartupCursor origin t 0x1910 ∧ Keep s t [0,1,2,7] ∧
      gpr t 2 = gpr s 7 ∧ dword t 0 = flag32 (reserved p) ∧
      gpr t 7 = 0 ∧ octet t 1 = 0 := by
  obtain ⟨a,ha,ka,dst,ix,z,v⟩ := headerPath h page
  have src : Source a (gpr a 6) p := by
    rw [ka 6 (by decide)]; exact page.same (ha.mem.trans h.mem.symm)
  obtain ⟨b,hb,kb,_,ok⟩ := reserveLoop ha src ix z v 1055 (by decide)
  obtain ⟨c,hc,gc⟩ := at190c hb
  obtain ⟨t,ht,gt⟩ := at190e hc
  refine ⟨t,ht,?_,by rw [gt,gc]; exact (kb 2 (by decide)).trans dst,
    by rw [dword,gt,gc]; exact ok,by rw [gt,gc,BitVec.xor_self]; rfl,
    by rw [octet,gt,BitVec.xor_self]; rfl⟩
  intro r hr
  have cut : ∀ j ∉ ([0,1,2,7] : List Reg), j ≠ 1 ∧ j ≠ 7 ∧ j ∉ ([0,1] : List Reg) := by decide
  obtain ⟨ne,other,off⟩ := cut _ hr
  rw [gt,gc]
  simp only [setReg,ne,other,ite_false,kb _ off,ka _ hr]

end JobChannel.HTTPS.Agent.ServiceElf.Launch.Machine
