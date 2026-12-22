import Harness.Proofs.ProcessToolsStackWords

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open ToolsShared
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

structure Unwind (c : Region) (origin s : CPU) (ip : Nat) (pos : Word) (xs : List Word) : Prop where
  cursor : ToolsTrace.Cursor c origin s ip
  loaded : Loaded s.external
  sp : stackPtr s = pos
  saved : StackWords s.external pos xs

variable {c : Region} {origin s : CPU} {ip : Nat} {pos v : Word} {xs : List Word}

theorem Unwind.pop (h : Unwind c origin s ip pos (v::xs)) (j : Nat) (d : Reg)
    (len : Nat) {bs : Bytes}
    (run : StepEffect (DataPopPre (pcAt ip)) (codeRange (pcAt ip) bs)
      (popR64Effect (σ := Mem) (pcAt ip) len d))
    (exactly : StepExact (DataPopPre (pcAt ip)) (codeRange (pcAt ip) bs)
      (popR64Effect (σ := Mem) (pcAt ip) len d))
    (base : pcAt c.base + BitVec.ofNat 64 (ip-c.base) = pcAt ip)
    (bytes : (c.bytes.drop (ip-c.base)).take bs.length = bs)
    (dest : pcAt ip + BitVec.ofNat 64 len = pcAt j)
    (raw : ToolsTrace.EncodingAt ip bs := by unfold ToolsTrace.EncodingAt; kernel_rfl)
    (flow : ToolsTrace.Flows ip j := by unfold ToolsTrace.Flows ToolsTrace.Enough; kernel_rfl)
    (access : ToolsTrace.operandAt ip = .take := by kernel_rfl)
    (area : Area pos 8 := by unfold Area; decide)
    (range : (pcAt c.base).toNat ≤ (pcAt ip).toNat ∧
      (pcAt ip).toNat < (pcAt c.base).toNat + c.bytes.length := by decide) :
    ∃ t, Unwind c origin t j (pos+8) xs ∧ gpr t d = v ∧ Keep s t [4,d] := by
  have read : DataReadable s (stackPtr s) 8 := by rw [h.sp]; exact h.loaded.read area
  have top : stackTop s = v := by
    change memLoad s.external (stackPtr s) 64 = _
    rw [h.sp]
    exact h.saved.head
  obtain ⟨t,ready,pc,popped⟩ :=
    ToolsTrace.popReg h.cursor.toSite read j d len run exactly base bytes dest raw flow access
  have member : Member c s := by rw [Member,h.cursor.rip]; exact range
  have site : Binary.Site c t j :=
    ⟨ready,pc,h.cursor.wide,CodeIn.of_external_eq popped.mem h.cursor.text⟩
  have path : ToolsTrace.Cursor c s t j := ⟨site,.cons member popped.trace (.nil _),popped.mem⟩
  refine ⟨t,⟨h.cursor.join path,?_,?_,?_⟩,popped.set.trans top,popped.keep⟩
  · rw [popped.mem]; exact h.loaded
  · exact popped.rsp.trans (congrArg (fun x : Word => x + 8) h.sp)
  · rw [popped.mem]; exact h.saved.tail

theorem Unwind.back (h : Unwind c origin s ip pos [v])
    (base : pcAt c.base + BitVec.ofNat 64 (ip-c.base) = pcAt ip)
    (bytes : (c.bytes.drop (ip-c.base)).take 1 = [0xc3])
    (raw : ToolsTrace.EncodingAt ip [0xc3] := by unfold ToolsTrace.EncodingAt; kernel_rfl)
    (access : ToolsTrace.operandAt ip = .ret := by kernel_rfl)
    (area : Area pos 8 := by unfold Area; decide)
    (low : v.toNat < memoryLimit Mem := by decide)
    (zero : ToolsTrace.needed v = 0 := by kernel_rfl)
    (range : (pcAt c.base).toNat ≤ (pcAt ip).toNat ∧
      (pcAt ip).toNat < (pcAt c.base).toNat + c.bytes.length := by decide) :
    ∃ t, ToolsTrace.LocalPath c origin t ∧ ReadyToStep t ∧ t.RIP = v ∧
      stackPtr t = pos+8 ∧ t.external = origin.external ∧ Keep s t [4] := by
  have read : DataReadable s (stackPtr s) 8 := by rw [h.sp]; exact h.loaded.read area
  have top : stackTop s = v := by
    change memLoad s.external (stackPtr s) 64 = _
    rw [h.sp]
    exact h.saved.head
  obtain ⟨t,r⟩ := ToolsTrace.ret h.cursor.toSite read (by rw [top]; exact low) base bytes raw access
  have member : Member c s := by rw [Member,h.cursor.rip]; exact range
  have address := r.rip.trans top
  exact ⟨t,h.cursor.route.join (.cons member (r.trace (by rw [address]; exact zero)) (.nil _)),
    r.ready,address,by rw [r.rsp,h.sp],r.mem.trans h.cursor.mem,r.keep⟩

end JobChannel.HTTPS.Agent.ProcessTools
