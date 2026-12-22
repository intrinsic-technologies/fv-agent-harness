import Harness.Proofs.HighTextProtectedActive
import Harness.Proofs.ProcessHighDeliverProtectedQuoteSites
import Harness.Proofs.ProcessHighDeliverProtectedSpec

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Quote.Protected
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)
open ServiceElf.Transport (SafeReturn)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {stop pc : Nat} {p : Word} {pat raw : Bytes} {r : Option Bytes} {ch : UInt8}

open _root_.JobChannel.Harness

structure ProtectedRun (s t : X86.State σ) (pc stop i : Nat) (raw xs : Bytes) : Prop
    extends ProtectedActive code s t pc where
  regs : Regs s t i raw
  src : Source s i raw
  rem : Remaining t.external (gpr s 7) stop xs

theorem ProtectedRun.forget (h : ProtectedRun s t pc stop i raw xs) : Quote.Run s t pc stop i raw xs :=
  ⟨h.toProtectedActive.toActive,h.regs,h.src,h.rem⟩

theorem ProtectedRun.pos (h : ProtectedRun s t pc stop i raw xs) (j : Nat) (le : j ≤ 8) :
    (slot s j).toNat = (stackPtr t).toNat + j := h.forget.pos j le

theorem ProtectedRun.writable (h : ProtectedRun s t pc stop i raw xs) (j n : Nat) (le : j+n ≤ 8) :
    Writable (slot s j) n := h.forget.writable j n le

theorem ProtectedRun.source (h : ProtectedRun s t pc stop i raw xs) :
    Buffer t.external (bump (gpr s 6) i) raw := h.forget.source

theorem ProtectedRun.write (h : ProtectedRun s t pc stop i raw xs) (q : PrivateCursor code t u j)
    {reg : Reg} {v : Word} (e : gpr u = setReg (gpr t) reg v)
    (free : reg ∉ preserved := by decide) (ns : (4 : Reg) ≠ reg := by decide) :
    ProtectedRun s u j stop i raw xs := by
  refine ⟨h.toProtectedActive.move q (by rw [e,setReg,ite_eq_right ns]),h.regs.keep ?_,
    h.src,q.mem.symm ▸ h.rem⟩
  intro r hr
  have ne : r ≠ reg := fun eq => free (eq ▸ hr)
  rw [e,setReg,ite_eq_right ne]

theorem ProtectedRun.same (h : ProtectedRun s t pc stop i raw xs) (q : PrivateCursor code t u j)
    (e : gpr u = gpr t) : ProtectedRun s u j stop i raw xs :=
  ⟨h.toProtectedActive.move q (by rw [e]),h.regs.keep (fun _ _ => by rw [e]),h.src,q.mem.symm ▸ h.rem⟩

theorem ProtectedRun.put [Separate σ] (h : ProtectedRun s t pc stop i raw xs)
    {v : BitVec n} (w : CertPut t u j x v) (pos : x = slot s k) (le : k+n/8 ≤ 8)
    (away : PrivatePC (pcAt j) := by decide) :
    ProtectedRun s u j stop i raw xs ∧ Delta t.external u.external (Span (slot s k) (n/8)) := by
  subst x
  have loc := h.pos k (by omega)
  have ok := h.writable k (n/8) le
  have d : Delta t.external u.external (Span (slot s k) (n/8)) :=
    w.mem.symm ▸ storeDelta _ t v ok
  refine ⟨⟨h.toProtectedActive.put found w ok (by unfold Span; intros; left; omega) away,
    h.regs.keep (fun _ _ => by rw [w.regs]),h.src,?_⟩,d⟩
  obtain ⟨p,input,bound⟩ := h.rem
  have space := h.free
  have f := h.region
  have above := h.above
  have data := input.query
  unfold Space at space
  exact ⟨p,input.move d (by unfold Span; intros; omega) (by unfold Span; intros; omega),bound⟩

variable [StackModel σ] [Separate σ]

omit [StackModel σ] in
theorem ProtectedRun.compare (h : ProtectedRun s t pc stop i raw xs)
    (test : ProtectedEatContract σ) (target : (pcAt j).toNat < memoryLimit σ)
    (invoke : DataWritable t (pushAddr t) 8 → ∃ u, CertPush t u 0x2a1a (pcAt j))
    (loc : gpr t 7 = gpr s 7)
    (data : Buffer t.external (gpr t 6) pat)
    (free : ∀ k, (gpr t 6).toNat ≤ k → k < (gpr t 6).toNat + pat.length → ¬ Below t 64 k)
    (small : pat.length < 2^32) (len : dword t 2 = word32 pat.length)
    (safe : SafeReturn (pcAt j) := by decide)
    (away : PrivatePC (pcAt j) := by decide) :
    ∃ u, ProtectedRun s u j stop i raw ((eat xs pat).getD xs) ∧ gpr u 0 = Eat.verdict (eat xs pat) ∧
      Delta t.external u.external (fun z => Below t 64 z ∨ Span (gpr s 7) 12 z) := by
  obtain ⟨p,v,end_⟩ := h.rem
  obtain ⟨u,res⟩ := h.toProtectedActive.compare test found target invoke v loc data free small len safe away
  exact ⟨u,⟨res.point,h.regs.keep res.kept,h.src,res.remaining end_ v⟩,res.value,res.change⟩

omit [Separate σ] in
theorem certFinish (h : ProtectedActive code s t 0x3031)
    (val : gpr t 0 = Eat.verdict r) (out : ReturnedView t.external (gpr s 7) stop r) :
    BothResult s stop r := by
  obtain ⟨a,pa,ga⟩ := step3031 (PrivateCursor.start h.toSite)
  have e := h.exit (x := Eat.verdict r) pa (by rw [ga]; rfl) (by rw [ga]; exact val)
  obtain ⟨u,back,mem,trace,held⟩ := restoreFrame e
  exact h.resultBoth back mem out trace held

omit [Separate σ] in
theorem certFail (h : ProtectedActive code s t 0x302f) : BothResult s stop none := by
  obtain ⟨u,pu,gu⟩ := step302f (PrivateCursor.start h.toSite)
  exact certFinish (h.move pu (by rw [gu]; rfl)) (by rw [gu,BitVec.xor_self]; rfl)
    (by intro _ e; contradiction)

theorem certClose (test : ProtectedEatContract σ) (h : ProtectedActive code s t 0x3019) (loc : gpr t 3 = gpr s 7)
    (rem : Remaining t.external (gpr s 7) stop xs) : BothResult s stop (eat xs [34]) := by
  obtain ⟨p,v,bound⟩ := rem
  obtain ⟨a,pa,ga⟩ := step3019 (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := step3020 pa
  obtain ⟨c,pc,gc⟩ := step3023 pb
  have hc := h.move pc (by rw [gc,gb,ga]; rfl)
  obtain ⟨d,md⟩ := hc.literal test found (Nat.lt_of_lt_of_le (by decide) h.wide)
    (step3028 hc.toSite) (pc.mem.symm ▸ v) (by rw [gc,gb,ga]; exact loc) stringImage.1
    (by rw [gc,gb,ga]; rfl) (by rw [dword,gc]; rfl)
  obtain ⟨u,pu,gu⟩ := step302d (PrivateCursor.start md.point.toSite)
  refine certFinish (md.point.move pu (by rw [gu])) (by rw [gu]; exact md.value) ?_
  intro ys eq
  have next := md.remaining bound (pc.mem.symm ▸ v)
  rw [eq] at next
  exact pu.mem.symm ▸ next

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Quote.Protected
