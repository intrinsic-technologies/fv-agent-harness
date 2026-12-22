import Harness.Proofs.ServiceLaunchCopy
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

theorem padPc (i : Nat) (lt : i < 3034) :
    (if !(BitVec.ofNat 64 (1062+(i+1)) == 0x1000) then 0x1930 else 0x1944 : Nat) =
      loopAt 0x1930 0x1944 3034 (i+1) := by
  rw [show (0x1000 : Word) = BitVec.ofNat 64 4096 by rfl,
    branchAt 0x1930 0x1944 4096 _ (by omega) (by decide)]
  unfold loopAt
  split <;> split <;> omega

end

variable [DataModel σ] {p : ByteArray} {ok : Bool}

theorem padding (h : StartupCursor origin s 0x1930)
    (page : Source s (gpr s 6) p) (idx : gpr s 7 = 1062) (zero : gpr s 8 = 0)
    (init : dword s 0 = flag32 ok) :
    ∀ i, i ≤ 3034 → ∃ t, StartupCursor origin t (loopAt 0x1930 0x1944 3034 i) ∧
      Keep s t [0,7] ∧ gpr t 7 = BitVec.ofNat 64 (1062+i) ∧
      dword t 0 = flag32 (check (fun i => baByte p (1062+i) == 0) ok i) := by
  intro i
  induction i with
  | zero => exact fun _ => ⟨s,h,fun _ _ => rfl,idx,init⟩
  | succ i ih =>
    intro le
    obtain ⟨a,ha,ka,ia,oa⟩ := ih (by omega)
    rw [loopAt,ite_eq_right (by omega)] at ha
    have addr : gpr a 6 + (gpr a 7 <<< 0) + 0 = bump (gpr s 6) (1062+i) := by
      rw [ka 6 (by decide),ia,BitVec.shiftLeft_zero]; exact BitVec.add_zero _
    have src := page.same (ha.mem.trans h.mem.symm)
    obtain ⟨b,hb,gb,fb⟩ := at1930 ha (by rw [addr]; exact src.read _ (by omega))
    rw [addr,src.value _ (by omega)] at fb
    obtain ⟨c,hc,gc⟩ := at1934 hb
    obtain ⟨d,hd,gd⟩ := at1938 hc
    obtain ⟨e,he,ge,f⟩ := at193b hd
    obtain ⟨t,ht,gt⟩ := at1942 he
    have next : gpr d 7 = BitVec.ofNat 64 (1062+(i+1)) := by
      rw [gd,gc,gb]
      change gpr a 7 + 1 = _
      rw [ia,← Nat.add_assoc]; exact (BitVec.ofNat_add _ _).symm
    rw [f,next,padPc _ le] at ht
    refine ⟨t,ht,?_,by rw [gt,ge]; exact next,?_⟩
    · intro j hj
      have same := ka j hj
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
      rw [gt,ge,gd,gc,gb]
      simp only [setReg,hj.1,hj.2,ite_false,same]
    · have z : dword b 8 = 0 := by rw [dword,gb,ka 8 (by decide),zero]; rfl
      have old : dword b 0 = _ := (show dword b 0 = dword a 0 by rw [dword,gb]; rfl).trans oa
      rw [fb,z,old,selectPad] at gc
      rw [dword,gt,ge,gd,gc,check]
      exact low32 _

end JobChannel.HTTPS.Agent.ServiceElf.Launch.Machine
