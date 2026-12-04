# µC/OS-II 的 16 项内核缺陷与修复

这些记录对应 µC/OS-II V2.93.01 的固定单核 ARMv7-A 配置。每条 Issue 给出实际行为、预期行为、修复位置和已有验证记录。

| 项目编号 | 缺陷与修复记录 |
| --- | --- |
| 01 | [#1 OS_TaskStat 使用的除数可能在两次采样之间变为零](https://github.com/soyo867/ucos2-rocq-public/issues/1) |
| 02 | [#2 OS_TaskStat 的整数转换会让 CPU 使用率超过 100%](https://github.com/soyo867/ucos2-rocq-public/issues/2) |
| 03 | [#3 OS_TCBInit 会让其他代码查到尚未登记完毕的任务](https://github.com/soyo867/ucos2-rocq-public/issues/3) |
| 04 | [#4 OSTaskRegGet 和 OSTaskRegSet 未识别无效的任务表项](https://github.com/soyo867/ucos2-rocq-public/issues/4) |
| 05 | [#5 OSTaskDel 会减掉调用者持有的一层调度锁](https://github.com/soyo867/ucos2-rocq-public/issues/5) |
| 06 | [#6 用 OS_PRIO_SELF 指定任务时可能绕过空闲任务保护](https://github.com/soyo867/ucos2-rocq-public/issues/6) |
| 07 | [#7 OSTaskSuspend 有时未识别出被挂起的正是当前任务](https://github.com/soyo867/ucos2-rocq-public/issues/7) |
| 08 | [#8 OSMutex_RdyAtPrio 调整其他持锁任务时覆盖了当前优先级](https://github.com/soyo867/ucos2-rocq-public/issues/8) |
| 09 | [#9 嵌套互斥锁释放后可能丢失其他锁仍需要的优先级](https://github.com/soyo867/ucos2-rocq-public/issues/9) |
| 10 | [#10 OSMutexDel 在没有等待者时可能留下过期的持锁任务优先级](https://github.com/soyo867/ucos2-rocq-public/issues/10) |
| 11 | [#11 OSFlagPend 在取消等待后重复摘除同一个等待节点](https://github.com/soyo867/ucos2-rocq-public/issues/11) |
| 12 | [#12 OSFlagPost 会沿用已经失效的事件组类型检查](https://github.com/soyo867/ucos2-rocq-public/issues/12) |
| 13 | [#13 OSFlagDel 可能将同一事件组重复放入空闲链表](https://github.com/soyo867/ucos2-rocq-public/issues/13) |
| 14 | [#14 OSFlagPend 可能将等待节点登记到已经回收的事件组](https://github.com/soyo867/ucos2-rocq-public/issues/14) |
| 15 | [#15 OSTaskChangePrio 修改当前任务时漏更新 OSPrioCur](https://github.com/soyo867/ucos2-rocq-public/issues/15) |
| 16 | [#16 OSTmr_Task 从应用回调返回后可能沿用失效的链表位置](https://github.com/soyo867/ucos2-rocq-public/issues/16) |

[浏览所有已修复的缺陷](https://github.com/soyo867/ucos2-rocq-public/issues?q=is%3Aissue%20is%3Aclosed%20label%3Abug)
