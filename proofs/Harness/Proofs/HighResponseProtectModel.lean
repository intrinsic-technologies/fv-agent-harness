import Harness.Proofs.HighResponseSpec
import Harness.Proofs.ServiceKeyReadAccess
import Harness.Proofs.ServiceKeyRegions

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.DecoderGuard
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Slot (CPU Mem home pages)
open Harness.Proofs.KernelSupport.LifterPaging

class Guard where
  root : CPU
  loaded : Ordinary.Data root.external

abbrev OrdinaryChanged (m m' : Mem) (P : Nat → Prop) := Decode.Changed m m' P
abbrev OrdinaryBack (s t : CPU) (after : Mem) (value : Word) := Decode.Back s t after value
abbrev OrdinaryDone (s t : CPU) (bs : Bytes) := Decode.ReplyDone s t bs
abbrev OrdinaryChange (s t : CPU) := Binary.Change s t 0x100160390 (2^64)
abbrev OrdinaryCert (s t : CPU) := CertStep s t

variable [Guard] {s t : CPU} {m m' : Mem} {c : Region} {i n : Nat} {x : Word}
  {v : BitVec n} {P : Nat → Prop} {value : Word} {bs : Bytes}

structure Snapshot (m : Mem) : Prop where
  live : Ordinary.Data m
  same : ∀ x : Word, ¬ Decode.Area x 1 →
    PhysicalMemory.read m x = PhysicalMemory.read Guard.root.external x

theorem Snapshot.start : Snapshot Guard.root.external :=
  ⟨Guard.loaded,fun _ _ => rfl⟩

theorem Snapshot.store (h : Snapshot m) (ok : Decode.Area x (n/8)) :
    Snapshot (memStore m x v) := by
  have d := Decode.change m x v (by unfold Decode.Area at ok; omega)
  refine ⟨d.live h.live,fun y hy => (d.keep y ?_).trans (h.same y hy)⟩
  intro hit
  apply hy
  unfold Decode.Area at ok ⊢
  unfold Decode.SpanAt at hit
  omega

theorem Snapshot.keep (a : Snapshot s.external) (b : Snapshot t.external) :
    Code.PreservesPrivate s t := by
  intro y secret
  have away : ¬ Decode.Area y 1 := by
    change (0x100de79a4 ≤ y.toNat ∧ y.toNat < 0x100de7db0) ∨
      (0x103ef0000 ≤ y.toNat ∧ y.toNat < 0x103ef1000) at secret
    unfold Decode.Area
    omega
  exact (b.same y away).trans (a.same y away).symm

theorem Snapshot.change (a : Snapshot s.external) (b : Snapshot t.external) :
    OrdinaryChange s t := by
  constructor
  · intro ty x n h
    change Virtual.Usable s.external x n at h
    change Virtual.Usable t.external x n
    refine ⟨h.1,?_⟩
    intro j lt
    let y := x + BitVec.ofNat 64 j
    by_cases inArea : Decode.Area y 1
    · have r := b.live.readable t rfl y 1 inArea
      have bytes : Virtual.Usable t.external y 1 := r.mem
      have present := bytes.2 0 (by decide)
      change (PhysicalMemory.read t.external (y + 0#64)).isSome = true at present
      rw [BitVec.add_zero] at present
      exact present
    · change (PhysicalMemory.read t.external y).isSome = true
      rw [b.same y inArea,← a.same y inArea]
      exact h.2 j lt
  · intro y away
    have lo := BitVec.isLt y
    have off : ¬ Decode.Area y 1 := by unfold Decode.Area; omega
    exact (b.same y off).trans (a.same y off).symm

scoped instance (priority := high) fetch : MemoryModel Mem where
  toMemoryLayout := Virtual.layout home pages
  ModelReady s := Virtual.Ok s ∧ Snapshot s.external
  FetchReady := Virtual.Ok
  modelReady_of_fixedPart h f eq := ⟨h.1.other f eq,eq.symm ▸ h.2⟩
  modelReady_fetchReady h := h.1.other rfl rfl
  fetchReady_afterFetches h _ := h.other rfl rfl
  fetchReady_cs h := h.window.ctl.cpu.cs
  fetchReady_lma h := h.window.ctl.cpu.efer.lma
  fetchReady_cr0 h := h.window.ctl.cr0.toProtectedModePaging
  fetchSegment _ := ⟨_,rfl⟩
  fetchByte s k ip byte h top hb seg hs := by
    have eq : seg = nullDataSegment s.CS := (Except.ok.inj hs).symm
    subst seg
    exact h.fetch k top hb

scoped instance (priority := high) dataModel : DataModel Mem where
  DataReady := Virtual.Ok
  Accessible _ := Virtual.Usable
  dataReady_cs h := h.window.ctl.cpu.cs
  dataReady_lma h := h.window.ctl.cpu.efer.lma
  dataReady_debug h := h.window.ctl.cpu.debug
  dataReady_cpl {s} h := by
    have eq : s.CPL = 3 := h.window.ctl.user
    rw [eq]
    decide
  dataReady_smrr h := h.window.ctl.smrr
  dataReady_oracle h _ := h.other rfl rfl
  modelReady_dataReady h := h.1
  dataReady_of_fixedPart h f eq := h.other f eq
  modelReady_segments h := h.1.segments
  StoreSafe x k := Window.Span pages x.toNat k ∧ Decode.Area x k
  modelReady_memStore _ _ x h _ safe f eq := by
    refine ⟨h.1.store f x eq safe.1,?_⟩
    rw [eq]
    exact h.2.store safe.2
  alignmentOff h := h.align_ok
  canonical h := h.canonical
  lass h := h.lass_ok
  accessible_present h := h.2
  accessible_write {_ m _ _} x b h :=
    ⟨h.1,fun i hi => MemoryLayout.write_present m x _ b (h.2 i hi)⟩
  read_write_self m v _ x h _ i hi := by
    apply Virtual.read_written
    exact (Window.translates.mp (Window.reaches_byte home h.1 hi)).1
  read_write_offset m x y b diff := Virtual.read_other m x y b (fun eq => diff (eq ▸ rfl))
  translate h l mode k size pos bound shadow explicit cpl _ ok := by
    obtain ⟨ph,_,tr,id,_⟩ := Virtual.translate h.window l mode k size pos bound shadow
      (cpl.trans h.window.ctl.user) explicit ok.1
    exact ⟨_,tr,id⟩

scoped instance (priority := high) stackModel : StackModel Mem where
  modelReady_stack h := h.1.stack
  dataReady_cet h := h.window.ctl.cr4.toControlFlowEnforcementDisabled
  translateStack h l k size pos bound shadow explicit cpl _ ok := by
    obtain ⟨ph,_,tr,id,_⟩ := Virtual.translate h.window l .Memory_Write k size pos bound shadow
      (cpl.trans h.rpl) explicit ok.1
    exact ⟨_,tr,id⟩

theorem here (start : Guard.root = s) (h : Ordinary.Here c s i) : Binary.Site c s i := by
  rcases h with ⟨⟨cpu,ok,features,model⟩,ip,wide,text⟩
  exact ⟨⟨cpu,ok,features,model,start ▸ Snapshot.start⟩,ip,wide,text⟩

theorem ready (h : ReadyToStep t) : Ordinary.Ready t := by
  rcases h with ⟨cpu,ok,features,model⟩
  letI : MemoryModel Mem := Virtual.fetch
  exact ⟨cpu,ok,features,model.1⟩

theorem loaded (h : Ordinary.Data m) : Decode.Loaded m := by
  rcases h with ⟨text,read,write⟩
  refine ⟨text,?_,?_⟩
  · intro a eq y k ok
    obtain ⟨low,mem⟩ := read a eq y k ok
    exact ⟨low,mem⟩
  · intro a eq y k ok
    obtain ⟨low,mem,safe⟩ := write a eq y k ok
    exact ⟨low,mem,safe,ok⟩

theorem forgetLoaded (h : Decode.Loaded m) : Ordinary.Data m := by
  rcases h with ⟨text,read,write⟩
  letI : MemoryModel Mem := Virtual.fetch
  letI : DataModel Mem := Virtual.dataModel
  refine ⟨text,?_,?_⟩
  · intro a eq y k ok
    obtain ⟨low,mem⟩ := read a eq y k ok
    exact ⟨low,mem⟩
  · intro a eq y k ok
    obtain ⟨low,mem,safe⟩ := write a eq y k ok
    exact ⟨low,mem,safe.1⟩

theorem changed (d : Decode.Changed m m' P) : OrdinaryChanged m m' P := by
  rcases d with ⟨keep,live,rights⟩
  letI : MemoryModel Mem := Virtual.fetch
  letI : DataModel Mem := Virtual.dataModel
  refine ⟨keep,fun h => forgetLoaded (live (loaded h)),?_⟩
  intro ty a n h
  exact @rights ty a n h

theorem back (b : Decode.Back s t m value) : OrdinaryBack s t m value := by
  rcases b with ⟨path,ip,r,sp,mem,saved,val⟩
  letI : MemoryModel Mem := Virtual.fetch
  exact ⟨path,ip,ready r,sp,mem,saved,val⟩

theorem histArgs (a : Ordinary.Hist s) : Decode.HistoryArgs s := by
  rcases a with ⟨data,room,target,input,low,high⟩
  exact ⟨loaded data,room,target,input,low,high⟩

theorem replyArgs (a : Ordinary.Reply s) : Decode.ReplyArgs s := by
  rcases a with ⟨data,room,depth,target,input,model,out⟩
  exact ⟨loaded data,room,depth,target,input,model,out⟩

theorem constants (h : Ordinary.Strings m) : Decode.Constants m := by
  rcases h with ⟨imageBytes,read⟩
  refine ⟨imageBytes,?_⟩
  intro a eq y k lo hi
  obtain ⟨low,mem⟩ := read a eq y k lo hi
  exact ⟨low,mem⟩

theorem done (d : Decode.ReplyDone s t bs) : OrdinaryDone s t bs := by
  rcases d with ⟨result,delta,bytes,size,kept,sentinel⟩
  letI : MemoryModel Mem := Virtual.fetch
  letI : DataModel Mem := Virtual.dataModel
  exact ⟨back result,changed delta,bytes,size,kept,sentinel⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.DecoderGuard
