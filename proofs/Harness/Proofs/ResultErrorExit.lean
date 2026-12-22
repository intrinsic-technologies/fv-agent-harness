import Harness.Proofs.ResultErrorBody

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

namespace JobChannel.HTTPS.Agent.ProcessResults.Err
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsArgs (slotSP)
open Overflow
variable {track : Prop} {origin s t u : CPU} {xs ys : Bytes} {pc i j next ret : Nat} {src : Word}

private def PopAt (pc next : Nat) (r : Reg) : Prop :=
  ∀ {v : CPU}, Binary.Site callCode v pc → DataReadable v (stackPtr v) 8 →
    ∃ w, ReadyToStep w ∧ w.RIP = pcAt next ∧ ToolsTrace.Restored v w r (stackTop v)

private structure BeforeReturn (s t u : CPU) (next ret : Nat) : Prop where
  path : Safe t u
  site : Binary.Site callCode u next
  mem : u.external = t.external
  sp : stackPtr u = pushAddr s
  top : stackTop u = pcAt ret
  rdi : gpr u 7 = gpr t 7
  rsi : gpr u 6 = gpr t 6
  keep : Keep s u [0,1,2,4,6,7,8,9,10,11]

private theorem up (s : CPU) (i : Nat) :
    slotSP s (i+1) + BitVec.ofNat 64 (8*1) = slotSP s i :=
  BitVec.sub_add_cancel _ _

private theorem popFrame (h : Body track origin s t ret pc xs) (first : PopAt pc i 3)
    (second : PopAt i j 14) (third : PopAt j next 5)
    (off0 : Away pc := by unfold Away; decide) (off1 : Away i := by unfold Away; decide)
    (off2 : Away j := by unfold Away; decide) :
    ∃ u, BeforeReturn s t u next ret := by
  have low := h.low
  have high := h.room.2
  have lt := h.buf.descriptor.image
  obtain ⟨a,ra,ia,pa⟩ := first h.site (lt.read (.inr (by
    rw [h.sp,h.room.sp 4 (by decide)]
    omega)))
  have sa : stackPtr a = slotSP s 3 := by rw [pa.rsp,h.sp]; exact up s 3
  have la : Loaded a.external := pa.mem.symm ▸ lt
  obtain ⟨b,rb,ib,pb⟩ := second ⟨ra,ia,wide,la.code callCodeFound⟩ (la.read (.inr (by
    rw [sa,h.room.sp 3 (by decide)]
    omega)))
  have sb : stackPtr b = slotSP s 2 := by rw [pb.rsp,sa]; exact up s 2
  have lb : Loaded b.external := pb.mem.symm ▸ la
  obtain ⟨u,ru,iu,pu⟩ := third ⟨rb,ib,wide,lb.code callCodeFound⟩ (lb.read (.inr (by
    rw [sb,h.room.sp 2 (by decide)]
    omega)))
  have su : stackPtr u = slotSP s 1 := by rw [pu.rsp,sb]; exact up s 1
  have lu : Loaded u.external := pu.mem.symm ▸ lb
  have mem := pu.mem.trans (pb.mem.trans pa.mem)
  have ax : stackTop t = gpr s 3 := by
    change memLoad t.external (stackPtr t) 64 = _
    rw [h.sp,h.rbx]
  have bx : stackTop a = gpr s 14 := by
    change memLoad a.external (stackPtr a) 64 = _
    rw [sa,pa.mem,h.r14]
  have ux : stackTop b = gpr s 5 := by
    change memLoad b.external (stackPtr b) 64 = _
    rw [sb,pb.mem,pa.mem,h.rbp]
  have path : Safe t u := .cons (offAt h.site.rip off0) pa.trace
    (.cons (offAt ia off1) pb.trace (.cons (offAt ib off2) pu.trace (.nil _)))
  refine ⟨u,path,⟨ru,iu,wide,lu.code callCodeFound⟩,
    mem,su,?_,?_,?_,?_⟩
  · change memLoad u.external (stackPtr u) 64 = _
    rw [su,mem,h.resume]
  · rw [pu.keep 7 (by decide),pb.keep 7 (by decide),pa.keep 7 (by decide)]
  · rw [pu.keep 6 (by decide),pb.keep 6 (by decide),pa.keep 6 (by decide)]
  · intro x ne
    have n4 : x ≠ 4 := by intro eq; subst x; exact ne (by decide)
    by_cases n5 : x = 5
    · subst x
      rw [pu.set,ux]
    rw [pu.keep x (by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨n4,n5⟩)]
    by_cases n14 : x = 14
    · subst x
      rw [pb.set,bx]
    rw [pb.keep x (by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨n4,n14⟩)]
    by_cases n3 : x = 3
    · subst x
      rw [pa.set,ax]
    rw [pa.keep x (by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨n4,n3⟩)]
    apply h.keep
    simp only [List.mem_cons,List.not_mem_nil,or_false,n3,n5,n14,false_or] at ne ⊢
    exact ne

theorem plain (h : Body track origin s t ret 0x231f xs) (pos : 0 < xs.length)
    (flags : ToolsTrace.needed (pcAt ret) = 0) (low : (pcAt ret).toNat < memoryLimit Mem) :
    ∃ u, ErrorReturn s u ret xs ∧ (track → Safe origin u) := by
  obtain ⟨a,d⟩ := popFrame h @pop231f @pop2320 @pop2322
  have buf := h.buf.same d.mem
  have lo := h.low
  have hi := h.room.2
  obtain ⟨u,out⟩ := ret2323 d.site (buf.descriptor.image.read (.inr (by rw [d.sp,h.room.push]; omega)))
    (by rw [d.top]; exact low)
  have ip := out.rip.trans d.top
  have last := out.trace (by rw [ip]; exact flags)
  have path := d.path.join (.cons (offAt d.site.rip) last (.nil _))
  refine ⟨u,⟨h.route.join (routeOf path),out.ready,ip,(buf.same out.mem).assembled pos,
    by rw [out.mem,d.mem]; exact h.frame,?_⟩,fun g => (h.path g).join path⟩
  intro x ne
  by_cases n4 : x = 4
  · subst x
    change stackPtr u = stackPtr s
    rw [out.rsp,d.sp,pushAddr,BitVec.sub_add_cancel]
  rw [out.keep x (by simpa using n4)]
  apply d.keep
  simp only [List.mem_cons,List.not_mem_nil,or_false,n4,false_or] at ne ⊢
  exact ne

theorem detailed (lib : Library track) (h : Body track origin s t ret 0x2316 xs)
    (dst : gpr t 7 = 0x10000c000) (arg : gpr t 6 = src) (msg : Message src ys)
    (pos : 0 < xs.length) (flags : ToolsTrace.needed (pcAt ret) = 0)
    (low : (pcAt ret).toNat < memoryLimit Mem) :
    ∃ u, ErrorReturn s u ret (xs ++ ys) ∧ (track → Safe origin u) := by
  obtain ⟨a,d⟩ := popFrame h @pop2316 @pop2317 @pop2319
  obtain ⟨b,pb,eb⟩ := step231a d.site.tracked
  have buf := h.buf.same (pb.mem.trans d.mem)
  have lo := h.low
  have hi := h.room.2
  have sp : stackPtr b = pushAddr s := by change gpr b 4 = _; rw [eb]; exact d.sp
  have room : ToolsShared.Room b := by rw [ToolsShared.Room,sp,h.room.push]; omega
  have top : stackTop b = pcAt ret := by
    change memLoad b.external (stackPtr b) 64 = _
    rw [pb.mem,d.mem,sp]
    exact h.resume
  have range := msg.range
  obtain ⟨u,out,safe⟩ := lib.tail buf room (by omega) (.inr (by omega)) (msg.source buf.descriptor.image)
    (by rw [eb,d.rdi,dst]) (by rw [eb,d.rsi,arg]) pb.ready pb.rip top flags low
  have path := d.path.join (callPath pb.route)
  refine ⟨u,⟨h.route.join ((routeOf path).join out.route),out.ready,out.rip,
    out.buf.assembled (by rw [List.length_append]; omega),?_,?_⟩,
    fun g => (h.path g).join (path.join (safe g))⟩
  · have change := out.frame
    rw [pb.mem,d.mem] at change
    refine h.frame.trans (change.widen ?_)
    intro k hit
    rcases hit with spill | rest
    · left
      unfold Spills at spill ⊢
      rw [sp,h.room.push] at spill
      omega
    · exact Or.inr rest
  · intro x ne
    by_cases n4 : x = 4
    · subst x
      change stackPtr u = stackPtr s
      rw [out.sp,sp,pushAddr,BitVec.sub_add_cancel]
    have keep : x ∉ ([0,1,2,4,6,7,8,9,10,11] : List Reg) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,n4,false_or] at ne ⊢
      exact ne
    rw [out.keep x keep,eb,d.keep x keep]

end JobChannel.HTTPS.Agent.ProcessResults.Err
