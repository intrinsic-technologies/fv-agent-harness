import Harness.Proofs.ServiceLaunchStack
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

variable [DataModel σ] [Separate σ] {ra : Word} {p : ByteArray}

structure Marked (s t : X86.State σ) (ra : Word) (p : ByteArray) : Prop where
  path : StartupPath s t
  frame : Frame t 0x1944 2 [ra]
  kept : Kept s t
  sp : stackPtr t = stackPtr s
  src : gpr t 6 = srcAddr
  dst : gpr t 2 = dstAddr
  acc : octet t 1 = (orBytes p 1056 6).toBitVec
  flag : dword t 0 = flag32 (networkPage p)
  change : Binary.Change s t dstAddr.toNat (dstAddr.toNat+6)
  mac : Contains t.external dstAddr 6 (fun i => baByte p (1056+i))

theorem mark (h : Frame s 0x18e5 2 [ra]) (args : gpr s 6 = srcAddr ∧ gpr s 7 = dstAddr)
    (input : Inputs s p) (high : srcEnd ≤ (stackPtr s).toNat) : ∃ t, Marked s t ra p := by
  obtain ⟨a,ha,ka,dst,ok,idx,init⟩ := networkStart (beginCursor (h.site consumePin))
    (p := p) (by rw [args.1]; exact input.page)
  have sa : stackPtr a = stackPtr s := ka 4 (by decide)
  have ch : Binary.Change s a dstAddr.toNat (dstAddr.toNat+6) := .still ha.mem
  obtain ⟨b,path,inv,change,mac⟩ := macLoop (h.advance ha sa)
    ((ka 6 (by decide)).trans args.1) (dst.trans args.2)
    (input.page.same ha.mem) (((input.dest.move ch).slice (i := 0) (j := 6)
      (by decide) (by decide))) (by rw [sa]; exact high) idx init
  have pos : Frame b 0x1928 2 [ra] := inv.pos
  have cut := ch.then change
  obtain ⟨c,hc,gc⟩ := at1928 (beginCursor (pos.site consumePin))
  obtain ⟨d,hd,gd⟩ := at192d hc
  have page : Source d (gpr d 6) p := by
    have src : gpr d 6 = srcAddr := by
      rw [gd,gc]; exact (inv.keep 6 (by decide)).trans ((ka 6 (by decide)).trans args.1)
    rw [src]; exact (input.page.move cut (.inl (by decide))).same hd.mem
  have flag : dword d 0 = flag32 (reserved p) := by
    rw [dword,gd,gc]; change (gpr b 0).setWidth 32 = _
    rw [inv.keep 0 (by decide)]; exact ok
  obtain ⟨t,ht,kt,_,ans⟩ := padding hd page (by rw [gd,gc]; rfl)
    (by rw [gd,BitVec.xor_self]; rfl) flag 3034 (by decide)
  have same (j : Reg) (free : j ∈ [2,4,6] ∨ j ∈ preserved) : gpr t j = gpr a j := by
    have safe : ∀ r : Reg, (r ∈ [2,4,6] ∨ r ∈ preserved) → r ∉ ([0,7] : List Reg) ∧
        r ≠ 8 ∧ r ≠ 7 ∧ r ∉ ([7,1,8] : List Reg) := by decide
    obtain ⟨x,y,z,w⟩ := safe j free
    rw [kt j x,gd,gc]
    simp only [setReg,y,z,ite_false,inv.keep j w]
  have sp : stackPtr t = stackPtr b := by
    change gpr t 4 = gpr b 4
    rw [same 4 (by decide),inv.keep 4 (by decide)]
  refine ⟨t,ha.route.join (path.join ht.route),pos.advance ht sp,?_,
    (same 4 (by decide)).trans sa, (same 6 (by decide)).trans ((ka 6 (by decide)).trans args.1),
    (same 2 (by decide)).trans (dst.trans args.2),?_,ans,
    cut.then (.still ht.mem),by rw [ht.mem]; exact mac⟩
  · intro j hj
    have safe : ∀ j ∈ preserved, j ∉ ([0,1,2,7] : List Reg) := by decide
    rw [same j (.inr hj),ka j (safe j hj)]
  · rw [octet,kt 1 (by decide),gd,gc]; exact inv.acc

def PadUnchanged (s t : X86.State σ) :=
  ∀ i, 6 ≤ i → i < 8 → PhysicalMemory.read t.external (bump dstAddr i) =
    PhysicalMemory.read s.external (bump dstAddr i)

structure Validated (s t : X86.State σ) (ra : Word) (p : ByteArray) : Prop where
  path : StartupPath s t
  frame : Frame t (if Page.network p then 0x196f else 0x1a08) 2 [ra]
  kept : Kept s t
  sp : stackPtr t = stackPtr s
  dst : gpr t 2 = dstAddr
  delta : Delta s t (stackPtr s).toNat
  clear : Contains t.external srcAddr 4096 (fun _ => 0)
  mac : Contains t.external dstAddr 6 (fun i => baByte p (1056+i))
  pad : PadUnchanged s t

theorem validate (h : Frame s 0x18e5 2 [ra]) (args : gpr s 6 = srcAddr ∧ gpr s 7 = dstAddr)
    (input : Inputs s p) (high : srcEnd ≤ (stackPtr s).toNat) : ∃ t, Validated s t ra p := by
  obtain ⟨a,m⟩ := mark h args input high
  obtain ⟨b,wb,pb,kb,db,zero⟩ := pageClear m.frame m.src (input.source.move m.change)
    (by rw [m.sp]; exact high)
  have mac := m.mac.next db (.inl (by decide)) (by decide)
  have dst := (kb 2 (by decide)).trans m.dst
  obtain ⟨t,ht,gt⟩ := macTest (beginCursor (pb.site consumePin)) (p := p)
    (by rw [dword,kb 0 (by decide)]; exact m.flag) dst
    (by rw [octet,kb 1 (by decide)]; exact m.acc) (db.read (m.change.read input.mac)) mac
  rw [accepted_eq input.size] at ht
  have start := Delta.dest m.change (Nat.le_refl _) (by decide) high
  refine ⟨t,m.path.join (wb.join ht.route),pb.advance ht (congrFun gt 4),?_,
    (congrFun gt 4).trans ((kb 4 (by decide)).trans m.sp),by rw [gt,dst],
    (start.join (.page db high)).join (.same ht.mem),by rw [ht.mem]; exact zero,
    by rw [ht.mem]; exact mac,?_⟩
  · intro j hj
    have safe : ∀ j ∈ preserved, j ∉ ([7] : List Reg) := by decide
    rw [gt,kb j (safe j hj),m.kept j hj]
  · intro i lo hi
    have addr := input.dest.address (i := i) (by omega)
    have bound : (bump dstAddr i).toNat < srcAddr.toNat := by
      rw [addr]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) (by decide)
    rw [ht.mem,db.other _ (.inl bound),m.change.other _ (.inr (by rw [addr]; omega))]

end JobChannel.HTTPS.Agent.ServiceElf.Launch.Machine
